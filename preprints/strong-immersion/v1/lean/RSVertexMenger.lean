/-
The finite simple-graph proof and its path interface below are adapted from
mahdi-jfri/GraphMinor, commit 438ee57351039d9a115ab6df0b7f29e9a6923e92,
files GraphMinor/Menger/SimpleGraph.lean and GraphMinor/Hypergraph/Basic.lean.
Upstream license: Apache-2.0. See RSVertexMenger.LICENSE.
Changes: standalone imports, local namespace, and Lean 4.32 compatibility.
-/

import RSTieBreaker
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice

/-!
# Menger's theorem for finite simple graphs

This file proves Menger's theorem for finite simple graphs (`VertexMenger.exists_disjointPaths`),
following Göring's short proof by induction on the number of edges
(F. Göring, *Short proof of Menger's theorem*, Discrete Math. 219 (2000) 295–296; see also the
first proof of Theorem 3.3.1 in R. Diestel, *Graph Theory*).
-/

namespace ImmersionAssembly.RobertsonSeymour.VertexMenger

open SimpleGraph

variable {V : Type*}

/-- A path of the simple graph `K` from `X` to `Y`: a path of `K` whose first vertex is in `X` and
whose last vertex is in `Y`. It may have a single vertex, in `X ∩ Y`. -/
structure PathFromTo (K : SimpleGraph V) (X Y : Set V) where
  /-- The first vertex. -/
  first : V
  /-- The last vertex. -/
  last : V
  /-- The path. -/
  walk : K.Walk first last
  isPath : walk.IsPath
  first_mem : first ∈ X
  last_mem : last ∈ Y

/-- There are `k` mutually vertex-disjoint paths of `K` from `X` to `Y`. -/
def HasDisjointPaths (K : SimpleGraph V) (X Y : Set V) (k : ℕ) : Prop :=
  ∃ P : Fin k → PathFromTo K X Y,
    Pairwise fun i j ↦ Disjoint {x | x ∈ (P i).walk.support} {x | x ∈ (P j).walk.support}

/-- `S` is an `A`-`B` separator in `K`: every path in `K` from `A` to `B` meets `S`. -/
private def IsSeparator (K : SimpleGraph V) (A B S : Set V) : Prop :=
  ∀ P : PathFromTo K A B, ∃ x ∈ P.walk.support, x ∈ S

private lemma IsSeparator.exists_mem_support_of_walk {K : SimpleGraph V} {A B S : Set V}
    (hS : IsSeparator K A B S) {u v : V} (hu : u ∈ A) (hv : v ∈ B) (w : K.Walk u v) :
    ∃ x ∈ w.support, x ∈ S := by
  classical
  obtain ⟨x, hx, hxS⟩ := hS ⟨u, v, w.bypass, w.bypass_isPath, hu, hv⟩
  exact ⟨x, w.support_bypass_subset_support hx, hxS⟩

private lemma hasDisjointPaths_of_edgeSet_eq_empty [Finite V] (K : SimpleGraph V) (A B : Set V)
    (hE : K.edgeSet = ∅) (k : ℕ) (h : ∀ S : Set V, IsSeparator K A B S → k ≤ S.ncard) :
    HasDisjointPaths K A B k := by
  have hsep : IsSeparator K A B (A ∩ B) := by
    intro P
    rcases P with ⟨u, v, w, _, hu, hv⟩
    cases w with
    | nil =>
      exact ⟨u, Walk.start_mem_support _, hu, hv⟩
    | cons hadj _ =>
      have he : s(u, _) ∈ K.edgeSet := K.mem_edgeSet.mpr hadj
      rw [hE] at he
      exact False.elim he
  have hk : k ≤ (A ∩ B).ncard := h (A ∩ B) hsep
  let _ : Fintype ↥(A ∩ B) := Fintype.ofFinite ↥(A ∩ B)
  have hcard : k ≤ Fintype.card ↥(A ∩ B) := by
    rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let e := (Fintype.equivFin ↥(A ∩ B)).symm
  let v : Fin k → ↥(A ∩ B) := fun i ↦ e (Fin.castLE hcard i)
  refine ⟨fun i ↦ ⟨(v i).1, (v i).1, .nil, .nil, (v i).2.1, (v i).2.2⟩, ?_⟩
  intro i j hij
  rw [Set.disjoint_left]
  intro z hzi hzj
  simp only [Set.mem_setOf_eq, Walk.support_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hzi hzj
  apply hij
  have hv_eq : v i = v j := Subtype.ext (hzi.symm.trans hzj)
  exact (Fin.castLE_injective hcard) (e.injective hv_eq)

/-- The graph obtained from `K` by contracting the edge `x y` into `x` and isolating `y`. -/
private def contractEdge (K : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ u ≠ y ∧ v ≠ y ∧
    (K.Adj u v ∨ (u = x ∧ K.Adj y v) ∨ (v = x ∧ K.Adj u y))
  symm := ⟨fun _ _ ⟨huv, huy, hvy, h⟩ ↦ ⟨huv.symm, hvy, huy,
    h.elim (fun h ↦ Or.inl h.symm)
      (fun h ↦ h.elim (fun ⟨rfl, h⟩ ↦ Or.inr (Or.inr ⟨rfl, h.symm⟩))
        (fun ⟨rfl, h⟩ ↦ Or.inr (Or.inl ⟨rfl, h.symm⟩)))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The image of a vertex set `A` when contracting `y` into `x`. -/
private def contractSet (x y : V) (A : Set V) : Set V :=
  {u | u ≠ y ∧ (u ∈ A ∨ (u = x ∧ y ∈ A))}

private lemma not_mem_support_of_contractEdge {K : SimpleGraph V} {x y u v : V}
    (w : (contractEdge K x y).Walk u v) (hu : u ≠ y) : y ∉ w.support := by
  induction w with
  | nil =>
    simp [hu.symm]
  | cons hadj rest ih =>
    rw [Walk.support_cons, List.mem_cons, not_or]
    exact ⟨hu.symm, ih hadj.2.2.1⟩

private lemma ncard_edgeSet_contractEdge_lt [Finite V] {K : SimpleGraph V} {x y : V}
    (hxy : K.Adj x y) : (contractEdge K x y).edgeSet.ncard < K.edgeSet.ncard := by
  classical
  let f : V → V := fun u ↦ if u = y then x else u
  have hsub : (contractEdge K x y).edgeSet ⊆ Sym2.map f '' (K.edgeSet \ {s(x, y)}) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet] at he
      rcases he with ⟨huv, huy, hvy, h⟩
      rcases h with huv' | ⟨rfl, hyv⟩ | ⟨rfl, huy'⟩
      · refine ⟨s(u, v), ⟨K.mem_edgeSet.mpr huv', ?_⟩, ?_⟩
        · simp only [Set.mem_singleton_iff, Sym2.eq_iff]
          rintro (⟨_, rfl⟩ | ⟨rfl, _⟩) <;> contradiction
        · simp [f, huy, hvy]
      · refine ⟨s(y, v), ⟨K.mem_edgeSet.mpr hyv, ?_⟩, ?_⟩
        · simp only [Set.mem_singleton_iff, Sym2.eq_iff]
          rintro (⟨rfl, rfl⟩ | ⟨_, rfl⟩)
          · exact hxy.ne rfl
          · exact huv rfl
        · simp [f, hvy]
      · refine ⟨s(u, y), ⟨K.mem_edgeSet.mpr huy', ?_⟩, ?_⟩
        · simp only [Set.mem_singleton_iff, Sym2.eq_iff]
          rintro (⟨rfl, _⟩ | ⟨rfl, rfl⟩)
          · exact huv rfl
          · exact hxy.ne rfl
        · simp [f, huy]
  have h1 : (contractEdge K x y).edgeSet.ncard ≤
      (Sym2.map f '' (K.edgeSet \ {s(x, y)})).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 : (Sym2.map f '' (K.edgeSet \ {s(x, y)})).ncard ≤ (K.edgeSet \ {s(x, y)}).ncard :=
    Set.ncard_image_le (Set.toFinite _)
  have h3 : (K.edgeSet \ {s(x, y)}).ncard + 1 = K.edgeSet.ncard :=
    Set.ncard_sdiff_singleton_add_one (K.mem_edgeSet.mpr hxy) (Set.toFinite _)
  omega

private lemma exists_liftWalk {K : SimpleGraph V} {x y : V} (hxy : K.Adj x y) {u v : V}
    (w : (contractEdge K x y).Walk u v) :
    ∃ w' : K.Walk u v, ∀ z ∈ w'.support, z ∈ w.support ∨ (z = y ∧ x ∈ w.support) := by
  induction w with
  | nil =>
    exact ⟨.nil, fun z hz ↦ Or.inl hz⟩
  | @cons u u' v hadj rest ih =>
    obtain ⟨w', hw'⟩ := ih
    rcases hadj.2.2.2 with huu' | ⟨rfl, hyu'⟩ | ⟨rfl, huy⟩
    · refine ⟨.cons huu' w', fun z hz ↦ ?_⟩
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Or.inl (Walk.start_mem_support _)
      · rcases hw' z hz with hz' | ⟨rfl, hx⟩
        · exact Or.inl (List.mem_cons_of_mem _ hz')
        · exact Or.inr ⟨rfl, List.mem_cons_of_mem _ hx⟩
    · refine ⟨.cons hxy (.cons hyu' w'), fun z hz ↦ ?_⟩
      rw [Walk.support_cons, Walk.support_cons, List.mem_cons, List.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · exact Or.inl (Walk.start_mem_support _)
      · exact Or.inr ⟨rfl, Walk.start_mem_support _⟩
      · rcases hw' z hz with hz' | ⟨rfl, _⟩
        · exact Or.inl (List.mem_cons_of_mem _ hz')
        · exact Or.inr ⟨rfl, Walk.start_mem_support _⟩
    · refine ⟨.cons huy (.cons hxy.symm w'), fun z hz ↦ ?_⟩
      rw [Walk.support_cons, Walk.support_cons, List.mem_cons, List.mem_cons] at hz
      have hxin : u' ∈ (Walk.cons hadj rest).support :=
        List.mem_cons_of_mem _ (Walk.start_mem_support _)
      rcases hz with rfl | rfl | hz
      · exact Or.inl (Walk.start_mem_support _)
      · exact Or.inr ⟨rfl, hxin⟩
      · rcases hw' z hz with hz' | ⟨rfl, _⟩
        · exact Or.inl (List.mem_cons_of_mem _ hz')
        · exact Or.inr ⟨rfl, hxin⟩

private lemma exists_liftStart {K : SimpleGraph V} {x y : V} (hxy : K.Adj x y) {A : Set V}
    {u : V} (hu : u ∈ contractSet x y A) :
    ∃ u₀ ∈ A, ∃ w : K.Walk u₀ u, ∀ z ∈ w.support, z = u ∨ (z = y ∧ u = x) := by
  rcases hu.2 with huA | ⟨rfl, hyA⟩
  · refine ⟨u, huA, .nil, fun z hz ↦ ?_⟩
    simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    exact Or.inl hz
  · refine ⟨y, hyA, hxy.symm.toWalk, fun z hz ↦ ?_⟩
    simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl rfl

private lemma exists_liftEnd {K : SimpleGraph V} {x y : V} (hxy : K.Adj x y) {B : Set V}
    {v : V} (hv : v ∈ contractSet x y B) :
    ∃ v₀ ∈ B, ∃ w : K.Walk v v₀, ∀ z ∈ w.support, z = v ∨ (z = y ∧ v = x) := by
  rcases hv.2 with hvB | ⟨rfl, hyB⟩
  · refine ⟨v, hvB, .nil, fun z hz ↦ ?_⟩
    simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    exact Or.inl hz
  · refine ⟨y, hyB, hxy.toWalk, fun z hz ↦ ?_⟩
    simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, rfl⟩

private lemma hasDisjointPaths_of_contractEdge {K : SimpleGraph V} {x y : V} (hxy : K.Adj x y)
    {A B : Set V} {k : ℕ}
    (h : HasDisjointPaths (contractEdge K x y) (contractSet x y A) (contractSet x y B) k) :
    HasDisjointPaths K A B k := by
  classical
  obtain ⟨P, hP⟩ := h
  have hlift : ∀ i : Fin k, ∃ Q : PathFromTo K A B,
      ∀ z ∈ Q.walk.support, z ∈ (P i).walk.support ∨ (z = y ∧ x ∈ (P i).walk.support) := by
    intro i
    obtain ⟨u₀, hu₀, w₁, hw₁⟩ := exists_liftStart hxy (P i).first_mem
    obtain ⟨w₂, hw₂⟩ := exists_liftWalk hxy (P i).walk
    obtain ⟨v₀, hv₀, w₃, hw₃⟩ := exists_liftEnd hxy (P i).last_mem
    let w := (w₁.append w₂).append w₃
    refine ⟨⟨u₀, v₀, w.bypass, w.bypass_isPath, hu₀, hv₀⟩, fun z hz ↦ ?_⟩
    have hzw := w.support_bypass_subset_support hz
    rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hzw
    rcases hzw with (hz₁ | hz₂) | hz₃
    · rcases hw₁ z hz₁ with rfl | ⟨rfl, hux⟩
      · exact Or.inl (Walk.start_mem_support _)
      · exact Or.inr ⟨rfl, Eq.mp (congrArg (· ∈ (P i).walk.support) hux) (Walk.start_mem_support _)⟩
    · exact hw₂ z hz₂
    · rcases hw₃ z hz₃ with rfl | ⟨rfl, hvx⟩
      · exact Or.inl (Walk.end_mem_support _)
      · exact Or.inr ⟨rfl, Eq.mp (congrArg (· ∈ (P i).walk.support) hvx) (Walk.end_mem_support _)⟩
  choose Q hQ using hlift
  refine ⟨Q, fun i j hij ↦ Set.disjoint_left.mpr fun z hzi hzj ↦ ?_⟩
  have hyi : y ∉ (P i).walk.support :=
    not_mem_support_of_contractEdge (P i).walk (P i).first_mem.1
  have hyj : y ∉ (P j).walk.support :=
    not_mem_support_of_contractEdge (P j).walk (P j).first_mem.1
  rcases hQ i z hzi with hzi' | ⟨rfl, hxi⟩ <;> rcases hQ j z hzj with hzj' | ⟨hzy, hxj⟩
  · exact Set.disjoint_left.mp (hP hij) hzi' hzj'
  · exact hyi (hzy ▸ hzi')
  · exact hyj hzj'
  · exact Set.disjoint_left.mp (hP hij) hxi hxj

private lemma exists_contractWalk {K : SimpleGraph V} {x y : V} (hxy : K.Adj x y)
    [DecidableEq V] {u v : V} (w : K.Walk u v) :
    let f : V → V := fun z ↦ if z = y then x else z
    ∃ w' : (contractEdge K x y).Walk (f u) (f v),
      ∀ z' ∈ w'.support, ∃ z ∈ w.support, f z = z' := by
  intro f
  induction w with
  | nil =>
    refine ⟨.nil, fun z' hz' ↦ ?_⟩
    simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz'
    exact ⟨_, Walk.start_mem_support _, hz'.symm⟩
  | @cons u u' v hadj rest ih =>
    obtain ⟨w', hw'⟩ := ih
    by_cases hfu : f u = f u'
    · refine ⟨w'.copy hfu.symm rfl, fun z' hz' ↦ ?_⟩
      rw [Walk.support_copy] at hz'
      obtain ⟨z, hz, rfl⟩ := hw' z' hz'
      exact ⟨z, List.mem_cons_of_mem _ hz, rfl⟩
    · have hadj' : (contractEdge K x y).Adj (f u) (f u') := by
        refine ⟨hfu, ?_, ?_, ?_⟩
        · dsimp [f]; split_ifs with h <;> [exact hxy.ne; exact h]
        · dsimp [f]; split_ifs with h <;> [exact hxy.ne; exact h]
        · by_cases hu : u = y <;> by_cases hu' : u' = y
          · exact False.elim (hfu (by simp [f, hu, hu']))
          · subst hu
            exact Or.inr (Or.inl ⟨by simp [f], by simpa [f, hu'] using hadj⟩)
          · subst hu'
            exact Or.inr (Or.inr ⟨by simp [f], by simpa [f, hu] using hadj⟩)
          · exact Or.inl (by simpa [f, hu, hu'] using hadj)
      refine ⟨.cons hadj' w', fun z' hz' ↦ ?_⟩
      rw [Walk.support_cons, List.mem_cons] at hz'
      rcases hz' with rfl | hz'
      · exact ⟨u, Walk.start_mem_support _, rfl⟩
      · obtain ⟨z, hz, rfl⟩ := hw' z' hz'
        exact ⟨z, List.mem_cons_of_mem _ hz, rfl⟩

private lemma exists_separator_of_not_contractEdge [Finite V] {K : SimpleGraph V} {x y : V}
    (hxy : K.Adj x y) {A B : Set V} {k : ℕ}
    (h : ∀ S : Set V, IsSeparator K A B S → k ≤ S.ncard)
    (hnot : ¬ ∀ S' : Set V,
      IsSeparator (contractEdge K x y) (contractSet x y A) (contractSet x y B) S' → k ≤ S'.ncard) :
    ∃ S : Set V, x ∈ S ∧ y ∈ S ∧ IsSeparator K A B S ∧ S.ncard = k := by
  classical
  push Not at hnot
  obtain ⟨S₀, hS₀_sep, hS₀_lt⟩ := hnot
  let S' : Set V := S₀ \ {y}
  have hS'_sep : IsSeparator (contractEdge K x y) (contractSet x y A) (contractSet x y B) S' := by
    intro P
    obtain ⟨z, hz, hzS₀⟩ := hS₀_sep P
    have hzy : z ≠ y := fun h ↦
      not_mem_support_of_contractEdge P.walk P.first_mem.1 (h ▸ hz)
    exact ⟨z, hz, hzS₀, hzy⟩
  have hS'_lt : S'.ncard < k :=
    lt_of_le_of_lt (Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _)) hS₀_lt
  let f : V → V := fun z ↦ if z = y then x else z
  have hf_mem : ∀ P : PathFromTo K A B, ∃ z ∈ P.walk.support, f z ∈ S' := by
    intro P
    have hu : f P.first ∈ contractSet x y A := by
      refine ⟨?_, ?_⟩
      · dsimp [f]; split_ifs with h <;> [exact hxy.ne; exact h]
      · dsimp [f]
        split_ifs with h
        · subst h; exact Or.inr ⟨rfl, P.first_mem⟩
        · exact Or.inl P.first_mem
    have hv : f P.last ∈ contractSet x y B := by
      refine ⟨?_, ?_⟩
      · dsimp [f]; split_ifs with h <;> [exact hxy.ne; exact h]
      · dsimp [f]
        split_ifs with h
        · subst h; exact Or.inr ⟨rfl, P.last_mem⟩
        · exact Or.inl P.last_mem
    obtain ⟨w', hw'⟩ := exists_contractWalk hxy P.walk
    obtain ⟨z', hz', hz'S'⟩ := hS'_sep.exists_mem_support_of_walk hu hv w'
    obtain ⟨z, hz, rfl⟩ := hw' z' hz'
    exact ⟨z, hz, hz'S'⟩
  have hxS' : x ∈ S' := by
    by_contra hx
    have hsep' : IsSeparator K A B S' := by
      intro P
      obtain ⟨z, hz, hfz⟩ := hf_mem P
      have hzy : z ≠ y := by
        intro hzy
        have : f z = x := by simp [f, hzy]
        exact hx (this ▸ hfz)
      have : f z = z := by simp [f, hzy]
      exact ⟨z, hz, this ▸ hfz⟩
    have := h S' hsep'
    omega
  let S : Set V := insert y S'
  have hS_sep : IsSeparator K A B S := by
    intro P
    obtain ⟨z, hz, hfz⟩ := hf_mem P
    by_cases hzy : z = y
    · exact ⟨z, hz, Or.inl hzy⟩
    · have : f z = z := by simp [f, hzy]
      exact ⟨z, hz, Or.inr (this ▸ hfz)⟩
  have hkS : k ≤ S.ncard := h S hS_sep
  have hSy : y ∉ S' := fun hy ↦ hy.2 rfl
  have hS_card_eq : S.ncard = S'.ncard + 1 := Set.ncard_insert_of_notMem hSy (Set.toFinite _)
  exact ⟨S, Or.inr hxS', Or.inl rfl, hS_sep, by omega⟩

private lemma exists_prefix_walk {K : SimpleGraph V} {S : Set V} {u v : V}
    (w : K.Walk u v) (hw : ∃ z ∈ w.support, z ∈ S) :
    ∃ z ∈ S, ∃ q : K.Walk u z,
      (∀ a ∈ q.support, a ∈ w.support) ∧ (∀ a ∈ q.support, a ∈ S → a = z) := by
  induction w with
  | nil =>
    obtain ⟨z, hz, hzS⟩ := hw
    simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    subst hz
    refine ⟨z, hzS, .nil, fun a ha ↦ ha, fun a ha _ ↦ ?_⟩
    simpa [Walk.support_nil] using ha
  | @cons u u' v hadj rest ih =>
    by_cases huS : u ∈ S
    · refine ⟨u, huS, .nil, fun a ha ↦ ?_, fun a ha _ ↦ ?_⟩
      · simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at ha
        subst ha
        exact Walk.start_mem_support _
      · simpa [Walk.support_nil] using ha
    · have hrest : ∃ z ∈ rest.support, z ∈ S := by
        obtain ⟨z, hz, hzS⟩ := hw
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact absurd hzS huS
        · exact ⟨z, hz, hzS⟩
      obtain ⟨z, hzS, q, hq_sub, hq_only⟩ := ih hrest
      refine ⟨z, hzS, .cons hadj q, ?_, ?_⟩
      · intro a ha
        rw [Walk.support_cons, List.mem_cons] at ha ⊢
        exact ha.imp_right (hq_sub a)
      · intro a ha haS
        rw [Walk.support_cons, List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact absurd haS huS
        · exact hq_only a ha haS

private lemma not_mem_edges_of_only_end_in_S {K : SimpleGraph V} {S : Set V} {x y : V}
    (hxy : K.Adj x y) (hxS : x ∈ S) (hyS : y ∈ S) {u z : V} (q : K.Walk u z)
    (hq : ∀ a ∈ q.support, a ∈ S → a = z) : s(x, y) ∉ q.edges := by
  intro he
  have hx_mem : x ∈ q.support := q.fst_mem_support_of_mem_edges he
  have hy_mem : y ∈ q.support := q.snd_mem_support_of_mem_edges he
  have hxz : x = z := hq x hx_mem hxS
  have hyz : y = z := hq y hy_mem hyS
  exact hxy.ne (hxz.trans hyz.symm)

private lemma isSeparator_of_deleteEdges_left {K : SimpleGraph V} {x y : V} (hxy : K.Adj x y)
    {A B S T : Set V} (hxS : x ∈ S) (hyS : y ∈ S) (hS : IsSeparator K A B S)
    (hT : IsSeparator (K.deleteEdges {s(x, y)}) A S T) : IsSeparator K A B T := by
  intro P
  obtain ⟨z, hzS, q, hq_sub, hq_only⟩ := exists_prefix_walk P.walk (hS P)
  have hne : s(x, y) ∉ q.edges := not_mem_edges_of_only_end_in_S hxy hxS hyS q hq_only
  let q' := q.toDeleteEdge s(x, y) hne
  obtain ⟨t, ht, htT⟩ := hT.exists_mem_support_of_walk P.first_mem hzS q'
  rw [Walk.support_transfer] at ht
  exact ⟨t, hq_sub t ht, htT⟩

private lemma isSeparator_of_deleteEdges_right {K : SimpleGraph V} {x y : V} (hxy : K.Adj x y)
    {A B S T : Set V} (hxS : x ∈ S) (hyS : y ∈ S) (hS : IsSeparator K A B S)
    (hT : IsSeparator (K.deleteEdges {s(x, y)}) S B T) : IsSeparator K A B T := by
  intro P
  have hrev_S : ∃ z ∈ P.walk.reverse.support, z ∈ S := by
    obtain ⟨z, hz, hzS⟩ := hS P
    exact ⟨z, Walk.support_reverse P.walk ▸ List.mem_reverse.mpr hz, hzS⟩
  obtain ⟨z, hzS, q, hq_sub, hq_only⟩ := exists_prefix_walk P.walk.reverse hrev_S
  have hne : s(x, y) ∉ q.reverse.edges := by
    rw [Walk.edges_reverse, List.mem_reverse]
    exact not_mem_edges_of_only_end_in_S hxy hxS hyS q hq_only
  let q' := q.reverse.toDeleteEdge s(x, y) hne
  obtain ⟨t, ht, htT⟩ := hT.exists_mem_support_of_walk hzS P.last_mem q'
  rw [Walk.support_transfer, Walk.support_reverse, List.mem_reverse] at ht
  have ht_rev := hq_sub t ht
  rw [Walk.support_reverse, List.mem_reverse] at ht_rev
  exact ⟨t, ht_rev, htT⟩

private lemma hasDisjointPaths_trans_of_separator [Finite V] {K : SimpleGraph V}
    {A B S : Set V} {k : ℕ} (hS_sep : IsSeparator K A B S) (hS_card : S.ncard = k)
    (hAS : HasDisjointPaths K A S k) (hSB : HasDisjointPaths K S B k) :
    HasDisjointPaths K A B k := by
  classical
  obtain ⟨P, hP⟩ := hAS
  obtain ⟨Q₀, hQ₀⟩ := hSB
  have hcard_S : Nat.card ↥S = k := by rw [Nat.card_coe_set_eq, hS_card]
  let p : Fin k → ↥S := fun i ↦ ⟨(P i).last, (P i).last_mem⟩
  have hp_inj : Function.Injective p := by
    intro i j hij
    by_contra hne
    have hlast : (P i).last = (P j).last := congrArg Subtype.val hij
    have h1 : (P i).last ∈ (P i).walk.support := Walk.end_mem_support _
    have h2 : (P i).last ∈ (P j).walk.support := by
      rw [hlast]
      exact Walk.end_mem_support _
    exact Set.disjoint_left.mp (hP hne) h1 h2
  have hp_bij : Function.Bijective p :=
    (Nat.bijective_iff_injective_and_card p).mpr ⟨hp_inj, by rw [Nat.card_fin, hcard_S]⟩
  let q₀ : Fin k → ↥S := fun j ↦ ⟨(Q₀ j).first, (Q₀ j).first_mem⟩
  have hq₀_inj : Function.Injective q₀ := by
    intro i j hij
    by_contra hne
    have hfirst : (Q₀ i).first = (Q₀ j).first := congrArg Subtype.val hij
    have h1 : (Q₀ i).first ∈ (Q₀ i).walk.support := Walk.start_mem_support _
    have h2 : (Q₀ i).first ∈ (Q₀ j).walk.support := by
      rw [hfirst]
      exact Walk.start_mem_support _
    exact Set.disjoint_left.mp (hQ₀ hne) h1 h2
  have hq₀_bij : Function.Bijective q₀ :=
    (Nat.bijective_iff_injective_and_card q₀).mpr ⟨hq₀_inj, by rw [Nat.card_fin, hcard_S]⟩
  let σ : Fin k ≃ Fin k := (Equiv.ofBijective p hp_bij).trans (Equiv.ofBijective q₀ hq₀_bij).symm
  let Q : Fin k → PathFromTo K S B := fun i ↦ Q₀ (σ i)
  have hQ : Pairwise fun i j ↦
      Disjoint {x | x ∈ (Q i).walk.support} {x | x ∈ (Q j).walk.support} :=
    fun i j hij ↦ hQ₀ (σ.injective.ne hij)
  have hPQ_eq : ∀ i : Fin k, (Q i).first = (P i).last := by
    intro i
    have h1 : q₀ (σ i) = p i :=
      (Equiv.ofBijective q₀ hq₀_bij).apply_symm_apply (p i)
    exact congrArg Subtype.val h1
  have hP_only : ∀ (i : Fin k) {z : V}, z ∈ (P i).walk.support → z ∈ S → z = (P i).last := by
    intro i z hz hzS
    obtain ⟨j, hj⟩ := hp_bij.surjective ⟨z, hzS⟩
    have hzj : z = (P j).last := (congrArg Subtype.val hj).symm
    have h_eq : i = j := by
      by_contra hne
      have h2 : z ∈ (P j).walk.support := by
        rw [hzj]
        exact Walk.end_mem_support _
      exact Set.disjoint_left.mp (hP hne) hz h2
    subst h_eq
    exact hzj
  have hQ_only : ∀ (i : Fin k) {z : V}, z ∈ (Q i).walk.support → z ∈ S → z = (P i).last := by
    intro i z hz hzS
    obtain ⟨j, hj⟩ := hp_bij.surjective ⟨z, hzS⟩
    have hzj : z = (P j).last := (congrArg Subtype.val hj).symm
    have h_eq : i = j := by
      by_contra hne
      have h2 : z ∈ (Q j).walk.support := by
        rw [hzj, ← hPQ_eq j]
        exact Walk.start_mem_support _
      exact Set.disjoint_left.mp (hQ hne) hz h2
    subst h_eq
    exact hzj
  have h_inter_in_S : ∀ (i j : Fin k) {z : V},
      z ∈ (P i).walk.support → z ∈ (Q j).walk.support → z ∈ S := by
    intro i j z hzP hzQ
    by_contra hzS
    have hneP : (P i).last ≠ z := fun h ↦ hzS (h ▸ (P i).last_mem)
    have hneQ : (Q j).first ≠ z := fun h ↦ hzS (h ▸ (Q j).first_mem)
    have hzQ_rev : z ∈ (Q j).walk.reverse.support :=
      Walk.support_reverse (Q j).walk ▸ List.mem_reverse.mpr hzQ
    let w₁ := (P i).walk.takeUntil z hzP
    let w₂ := ((Q j).walk.reverse.takeUntil z hzQ_rev).reverse
    have hw₁_not : (P i).last ∉ w₁.support :=
      Walk.endpoint_notMem_support_takeUntil (P i).isPath hzP hneP
    have hw₂_not : (Q j).first ∉ w₂.support := by
      rw [Walk.support_reverse, List.mem_reverse]
      exact Walk.endpoint_notMem_support_takeUntil (Q j).isPath.reverse hzQ_rev hneQ
    obtain ⟨s, hs, hsS⟩ :=
      hS_sep.exists_mem_support_of_walk (P i).first_mem (Q j).last_mem (w₁.append w₂)
    rw [Walk.mem_support_append_iff] at hs
    rcases hs with hs₁ | hs₂
    · have hs_eq : s = (P i).last :=
        hP_only i (Walk.support_takeUntil_subset_support _ _ hs₁) hsS
      exact hw₁_not (hs_eq ▸ hs₁)
    · rw [Walk.support_reverse, List.mem_reverse] at hs₂
      have hs_in_Q : s ∈ (Q j).walk.support := by
        have := Walk.support_takeUntil_subset_support _ _ hs₂
        rwa [Walk.support_reverse, List.mem_reverse] at this
      have hs_eq : s = (Q j).first := (hQ_only j hs_in_Q hsS).trans (hPQ_eq j).symm
      rw [Walk.support_reverse, List.mem_reverse] at hw₂_not
      exact hw₂_not (hs_eq ▸ hs₂)
  let R : Fin k → PathFromTo K A B := fun i ↦
    let w := (P i).walk.append ((Q i).walk.copy (hPQ_eq i) rfl)
    ⟨(P i).first, (Q i).last, w.bypass, w.bypass_isPath, (P i).first_mem, (Q i).last_mem⟩
  refine ⟨R, fun i j hij ↦ Set.disjoint_left.mpr fun z hzi hzj ↦ ?_⟩
  have hzi' := Walk.support_bypass_subset_support _ hzi
  have hzj' := Walk.support_bypass_subset_support _ hzj
  rw [Walk.mem_support_append_iff, Walk.support_copy] at hzi' hzj'
  rcases hzi' with hziP | hziQ <;> rcases hzj' with hzjP | hzjQ
  · exact Set.disjoint_left.mp (hP hij) hziP hzjP
  · have hzS := h_inter_in_S i j hziP hzjQ
    have h1 := hP_only i hziP hzS
    have h2 := hQ_only j hzjQ hzS
    exact hp_inj.ne hij (Subtype.ext (h1.symm.trans h2))
  · have hzS := h_inter_in_S j i hzjP hziQ
    have h1 := hQ_only i hziQ hzS
    have h2 := hP_only j hzjP hzS
    exact hp_inj.ne hij (Subtype.ext (h1.symm.trans h2))
  · exact Set.disjoint_left.mp (hQ hij) hziQ hzjQ

private lemma hasDisjointPaths_mono {K K' : SimpleGraph V} (hle : K ≤ K') {A B : Set V} {k : ℕ}
    (h : HasDisjointPaths K A B k) : HasDisjointPaths K' A B k := by
  obtain ⟨P, hP⟩ := h
  refine ⟨fun i ↦ ⟨(P i).first, (P i).last, (P i).walk.mapLe hle, (P i).isPath.mapLe _,
    (P i).first_mem, (P i).last_mem⟩, fun i j hij ↦ ?_⟩
  simpa only [Walk.support_mapLe_eq_support] using hP hij

private lemma exists_disjointPaths_aux [Finite V] :
    ∀ (n : ℕ) (K : SimpleGraph V) (A B : Set V), K.edgeSet.ncard = n →
      ∀ (k : ℕ), (∀ S : Set V, IsSeparator K A B S → k ≤ S.ncard) →
        HasDisjointPaths K A B k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro K A B hn k h
    rcases K.edgeSet.eq_empty_or_nonempty with hE | ⟨e, he⟩
    · exact hasDisjointPaths_of_edgeSet_eq_empty K A B hE k h
    · induction e using Sym2.ind with
      | _ x y =>
        have hxy : K.Adj x y := K.mem_edgeSet.mp he
        let K_con := contractEdge K x y
        let A' := contractSet x y A
        let B' := contractSet x y B
        by_cases hcon : ∀ S' : Set V, IsSeparator K_con A' B' S' → k ≤ S'.ncard
        · have hlt : K_con.edgeSet.ncard < n := hn ▸ ncard_edgeSet_contractEdge_lt hxy
          exact hasDisjointPaths_of_contractEdge hxy (ih _ hlt K_con A' B' rfl k hcon)
        · obtain ⟨S, hxS, hyS, hS_sep, hS_card⟩ :=
            exists_separator_of_not_contractEdge hxy h hcon
          let K_del := K.deleteEdges {s(x, y)}
          have hdel_lt : K_del.edgeSet.ncard < n := by
            have h1 : (K.edgeSet \ {s(x, y)}).ncard + 1 = K.edgeSet.ncard :=
              Set.ncard_sdiff_singleton_add_one he (Set.toFinite _)
            rw [edgeSet_deleteEdges]
            omega
          have hAS_sep : ∀ T : Set V, IsSeparator K_del A S T → k ≤ T.ncard :=
            fun T hT ↦ h T (isSeparator_of_deleteEdges_left hxy hxS hyS hS_sep hT)
          have hSB_sep : ∀ T : Set V, IsSeparator K_del S B T → k ≤ T.ncard :=
            fun T hT ↦ h T (isSeparator_of_deleteEdges_right hxy hxS hyS hS_sep hT)
          have hAS : HasDisjointPaths K A S k :=
            hasDisjointPaths_mono (K.deleteEdges_le _) (ih _ hdel_lt K_del A S rfl k hAS_sep)
          have hSB : HasDisjointPaths K S B k :=
            hasDisjointPaths_mono (K.deleteEdges_le _) (ih _ hdel_lt K_del S B rfl k hSB_sep)
          exact hasDisjointPaths_trans_of_separator hS_sep hS_card hAS hSB

/-- Menger's theorem for finite simple graphs: if every set of vertices meeting every path from
`A` to `B` has at least `k` vertices, there are `k` disjoint paths from `A` to `B`. -/
theorem exists_disjointPaths {V : Type*} (K : SimpleGraph V)
    (A B : Set V) (hfin : Finite V) (k : ℕ) (h : ∀ S : Set V, (∀ P : PathFromTo K A B,
      ∃ x ∈ P.walk.support, x ∈ S) → k ≤ S.ncard) : HasDisjointPaths K A B k :=
  exists_disjointPaths_aux K.edgeSet.ncard K A B rfl k h

end ImmersionAssembly.RobertsonSeymour.VertexMenger

namespace ImmersionAssembly.RobertsonSeymour

open Finset SimpleGraph

namespace VertexMenger

variable {V : Type*}

/-- If the family has as many members as the source set, the paths can be
indexed by their starting vertices. -/
theorem exists_indexed_paths [Finite V] {K : SimpleGraph V} {A : Finset V} {B : Set V}
    (paths : HasDisjointPaths K A B A.card) :
    ∃ P : A → PathFromTo K A B, (∀ a, (P a).first = a.val) ∧
      Pairwise fun i j => Disjoint {v | v ∈ (P i).walk.support} {v | v ∈ (P j).walk.support} := by
  classical
  obtain ⟨P, disjoint⟩ := paths
  let first (i : Fin A.card) : A := ⟨(P i).first, (P i).first_mem⟩
  have injective : Function.Injective first := by
    intro i j eq
    by_contra neq
    have h := Set.disjoint_left.mp (disjoint neq) (P i).walk.start_mem_support
    apply h
    change (P i).first ∈ (P j).walk.support
    have first_eq : (P i).first = (P j).first := congrArg Subtype.val eq
    rw [first_eq]
    exact (P j).walk.start_mem_support
  have bijective : Function.Bijective first := (Fintype.bijective_iff_injective_and_card (f := first)).mpr ⟨injective, by simp⟩
  let starts := Equiv.ofBijective first bijective
  refine ⟨fun a => P (starts.symm a), fun a => ?_, fun _ _ neq => disjoint (starts.symm.injective.ne neq)⟩
  exact congrArg Subtype.val (starts.apply_symm_apply a)

end VertexMenger

namespace Separation

variable {Q : Type*} {rank : ℕ} {G : MarkedHypergraph Q rank}

/-- The skeleton of the left subhypergraph with the vertices in `C` deleted. -/
def leftSkeletonAvoiding (s : Separation G) (C : Set (Fin G.vertices)) : SimpleGraph (Fin G.vertices) where
  Adj u v := s.LeftAdjacent u v ∧ u ∉ C ∧ v ∉ C
  symm := ⟨fun _ _ ⟨⟨ne, e, he, hu, hv⟩, cu, cv⟩ => ⟨⟨ne.symm, e, he, hv, hu⟩, cv, cu⟩⟩
  loopless := ⟨fun _ h => h.1.1 rfl⟩

theorem leftSkeletonAvoiding_le (s : Separation G) {C D : Set (Fin G.vertices)} (sub : C ⊆ D) :
    s.leftSkeletonAvoiding D ≤ s.leftSkeletonAvoiding C :=
  fun _ _ ⟨adj, hu, hv⟩ => ⟨adj, fun h => hu (sub h), fun h => hv (sub h)⟩

theorem Walk_support_leftSkeletonAvoiding {s : Separation G} {C : Set (Fin G.vertices)} {u v : Fin G.vertices}
    (p : (s.leftSkeletonAvoiding C).Walk u v) (hu : u ∈ s.leftVertices) (cu : u ∉ C) :
    ∀ x ∈ p.support, x ∈ s.leftVertices ∧ x ∉ C := by
  induction p with
  | nil =>
    intro x hx
    simpa using (List.mem_singleton.mp hx).symm ▸ (And.intro hu cu)
  | cons h q ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hu, cu⟩
    · obtain ⟨_, e, he, _, hv⟩ := h.1
      exact ih (s.leftClosed e he _ hv) h.2.2 x hx

private theorem leftSkeletonWalk_isChain {s : Separation G} {C : Set (Fin G.vertices)}
    {u v : Fin G.vertices} (p : (s.leftSkeletonAvoiding C).Walk u v) : p.support.IsChain s.LeftAdjacent := by
  induction p with
  | nil => exact List.isChain_singleton _
  | @cons _ b _ h q ih =>
    have head : q.support.head? = some b := by cases q <;> rfl
    exact List.IsChain.cons ih (by simp [head, h.1])

/-- A vertex cut between a prescribed set and the old boundary gives a
separation contained in the old left side. Edges of the old left side whose
ends all lie on the new left can also be put there. -/
theorem separationOfBoundaryVertexCut (s : Separation G) {X Z : Finset (Fin G.vertices)}
    (hx : X ⊆ s.leftVertices) (hz : Z ⊆ s.leftVertices) (S : Set (Fin G.vertices))
    (meets : ∀ p : VertexMenger.PathFromTo (s.leftSkeletonAvoiding X)
      (s.boundary \ X : Finset (Fin G.vertices)) (Z \ X : Finset (Fin G.vertices)),
        ∃ v ∈ p.walk.support, v ∈ S) :
    ∃ p : Separation G, p ≤ s ∧ X ⊆ p.boundary ∧ Z ⊆ p.leftVertices ∧ p.order ≤ X.card + S.ncard ∧
      ∀ e ∈ s.leftEdges, (∀ v ∈ G.ends e, v ∈ p.leftVertices) → e ∈ p.leftEdges := by
  classical
  let C := X ∪ (S.toFinite.toFinset ∩ s.leftVertices)
  let K := s.leftSkeletonAvoiding C
  let left := C ∪ s.leftVertices.filter (fun v => ∃ z ∈ Z \ C, K.Reachable z v)
  let right := s.rightVertices ∪ (s.leftVertices \ (left \ C))
  have xc : X ⊆ C := subset_union_left
  have cl : C ⊆ left := subset_union_left
  have cLeft : C ⊆ s.leftVertices := union_subset hx inter_subset_right
  have lc : left ⊆ s.leftVertices := union_subset cLeft (filter_subset _ _)
  have zl : Z ⊆ left := by
    intro z h
    by_cases hz' : z ∈ C
    · exact cl hz'
    · exact mem_union_right _ (mem_filter.mpr ⟨hz h, z, mem_sdiff.mpr ⟨h, hz'⟩, ⟨Walk.nil⟩⟩)
  have cr : C ⊆ right := by
    intro v hv
    exact mem_union_right _ (mem_sdiff.mpr ⟨cLeft hv, fun h => (mem_sdiff.mp h).2 hv⟩)
  have sbound {v : Fin G.vertices} (hv : v ∈ s.leftVertices) (hn : v ∉ C) : v ∉ S := by
    intro h
    exact hn (mem_union_right _ (mem_inter.mpr ⟨Set.Finite.mem_toFinset _ |>.mpr h, hv⟩))
  have propagate {u v : Fin G.vertices} (hu : u ∈ left) (cu : u ∉ C) (cv : v ∉ C)
      (hv : v ∈ s.leftVertices) (step : s.LeftAdjacent u v) : v ∈ left := by
    rcases mem_union.mp hu with hm | hm
    · exact (cu hm).elim
    · obtain ⟨z, hz', p⟩ := (mem_filter.mp hm).2
      have adj : K.Adj u v := ⟨step, cu, cv⟩
      exact mem_union_right _ (mem_filter.mpr ⟨hv, z, hz', p.trans adj.reachable⟩)
  have intersection : left ∩ right ⊆ C := by
    intro v hv
    obtain ⟨hl, hr⟩ := mem_inter.mp hv
    by_contra hC
    rcases mem_union.mp hr with hr | hr
    · have hsource : v ∈ s.boundary \ X := mem_sdiff.mpr
        ⟨mem_inter.mpr ⟨lc hl, hr⟩, fun h => hC (xc h)⟩
      rcases mem_union.mp hl with hv | hv
      · exact hC hv
      obtain ⟨z, hz', ⟨w⟩⟩ := (mem_filter.mp hv).2
      obtain ⟨hz', cz⟩ := mem_sdiff.mp hz'
      have htarget : z ∈ Z \ X := mem_sdiff.mpr ⟨hz', fun h => cz (xc h)⟩
      have sub : K ≤ s.leftSkeletonAvoiding X := s.leftSkeletonAvoiding_le xc
      obtain ⟨x, hmem, blocked⟩ := meets ⟨v, z, (w.reverse.mapLe sub).bypass,
        (w.reverse.mapLe sub).bypass_isPath, hsource, htarget⟩
      have hw : x ∈ w.reverse.support := by
        simpa only [Walk.support_mapLe_eq_support] using (w.reverse.mapLe sub).support_bypass_subset_support hmem
      obtain ⟨hleft, hnot⟩ := Walk_support_leftSkeletonAvoiding w.reverse (lc hl) hC x hw
      exact sbound hleft hnot blocked
    · exact (mem_sdiff.mp hr).2 (mem_sdiff.mpr ⟨hl, hC⟩)
  let p : Separation G := {
    leftVertices := left
    rightVertices := right
    leftEdges := s.leftEdges.filter (fun e => ∀ v ∈ G.ends e, v ∈ left)
    covers := by
      ext v
      refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
      by_cases hl : v ∈ left
      · exact mem_union_left _ hl
      · rcases s.coversVertex v with h | h
        · exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨h, fun h' => hl (mem_sdiff.mp h').1⟩))
        · exact mem_union_right _ (mem_union_left _ h)
    leftClosed := fun _ h => (mem_filter.mp h).2
    rightClosed := by
      intro e he v hv
      by_cases sel : e ∈ s.leftEdges
      · by_contra vr
        have vl := s.leftClosed e sel v hv
        have va : v ∈ left \ C := by
          by_contra h
          exact vr (mem_union_right _ (mem_sdiff.mpr ⟨vl, h⟩))
        have edgeNot : ¬ ∀ z ∈ G.ends e, z ∈ left := fun h => he (mem_filter.mpr ⟨sel, h⟩)
        push Not at edgeNot
        obtain ⟨z, hz', znot⟩ := edgeNot
        have zc : z ∉ C := fun h => znot (cl h)
        have vne : v ≠ z := fun eq => znot (eq ▸ (mem_sdiff.mp va).1)
        exact znot (propagate (mem_sdiff.mp va).1 (mem_sdiff.mp va).2 zc (s.leftClosed e sel z hz')
          ⟨vne, e, sel, hv, hz'⟩)
      · exact mem_union_left _ (s.rightClosed e sel v hv) }
  refine ⟨p, ⟨lc, subset_union_left, filter_subset _ _⟩, ?_, zl, ?_, ?_⟩
  · intro v hv
    exact mem_inter.mpr ⟨cl (xc hv), cr (xc hv)⟩
  · have cardBound := (card_union_le X (S.toFinite.toFinset ∩ s.leftVertices)).trans
      (Nat.add_le_add_left (card_le_card inter_subset_left) X.card)
    rw [← Set.ncard_eq_toFinset_card S] at cardBound
    exact (card_le_card intersection).trans cardBound
  · intro e he h
    exact mem_filter.mpr ⟨he, h⟩


/-- The vertex form of Menger for the boundary of the left side. The
separation lower bound need only hold after assigning to the left every
eligible edge from the old left side. -/
theorem boundaryVertexPaths (s : Separation G) {X Z : Finset (Fin G.vertices)}
    (hx : X ⊆ s.boundary) (hz : Z ⊆ s.leftVertices)
    (lower : ∀ p : Separation G, p ≤ s → X ⊆ p.boundary → Z ⊆ p.leftVertices →
      (∀ e ∈ s.leftEdges, (∀ v ∈ G.ends e, v ∈ p.leftVertices) → e ∈ p.leftEdges) → s.order ≤ p.order) :
    ∃ P : ↥(s.boundary \ X) → VertexMenger.PathFromTo (s.leftSkeletonAvoiding X)
        (s.boundary \ X : Finset (Fin G.vertices)) (Z \ X : Finset (Fin G.vertices)),
      (∀ a, (P a).first = a.val) ∧
        Pairwise fun i j => Disjoint {v | v ∈ (P i).walk.support} {v | v ∈ (P j).walk.support} := by
  have cut : ∀ S : Set (Fin G.vertices),
      (∀ p : VertexMenger.PathFromTo (s.leftSkeletonAvoiding X)
        (s.boundary \ X : Finset (Fin G.vertices)) (Z \ X : Finset (Fin G.vertices)),
          ∃ v ∈ p.walk.support, v ∈ S) → (s.boundary \ X).card ≤ S.ncard := by
    intro S meets
    have hl : X ⊆ s.leftVertices := hx.trans inter_subset_left
    obtain ⟨p, ps, inside, there, bound, edges⟩ := s.separationOfBoundaryVertexCut hl hz S meets
    have hp := lower p ps inside there edges
    have hs := card_sdiff_add_card_eq_card hx
    change (s.boundary \ X).card + X.card = s.order at hs
    omega
  exact VertexMenger.exists_indexed_paths
    (VertexMenger.exists_disjointPaths (s.leftSkeletonAvoiding X) _ _ inferInstance _ cut)

private theorem cons_tail_walk_support {K : SimpleGraph (Fin G.vertices)} {u v : Fin G.vertices}
    (p : K.Walk u v) : u :: p.support.tail = p.support := by cases p <;> rfl

/-- The separation witness in (7.3)(iii) implies the required vertex-disjoint
paths inside the left subhypergraph. -/
theorem boundaryPaths_of_no_smaller_separation (s : Separation G) {X : Finset (Fin G.vertices)}
    (hx : X ⊆ s.boundary) {e : Fin G.edges} (he : e ∈ s.leftEdges)
    (minimal : ∀ p : Separation G, p ≤ s → X ⊆ p.boundary → e ∈ p.leftEdges → s.order ≤ p.order) :
    Nonempty (s.BoundaryPaths X e) := by
  let Z := (G.ends e).toFinset
  have hz : Z ⊆ s.leftVertices := fun v hv => s.leftClosed e he v (List.mem_toFinset.mp hv)
  obtain ⟨P, start, disjoint⟩ := s.boundaryVertexPaths hx hz (fun p ps hX hZ closed =>
    minimal p ps hX (closed e he (fun v hv => hZ (List.mem_toFinset.mpr hv))))
  have supp (a : ↥(s.boundary \ X)) : a.val :: (P a).walk.support.tail = (P a).walk.support := by
    rw [← start a]
    exact cons_tail_walk_support (P a).walk
  refine ⟨⟨fun a => (P a).walk.support.tail, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a
    rw [supp a]
    exact (P a).isPath.support_nodup
  · intro a
    rw [supp a]
    exact leftSkeletonWalk_isChain (P a).walk
  · intro a v hv
    rw [supp a] at hv
    obtain ⟨inBoundary, outside⟩ := mem_sdiff.mp (P a).first_mem
    obtain ⟨hl, ho⟩ := Walk_support_leftSkeletonAvoiding (P a).walk (mem_inter.mp inBoundary).1 outside v hv
    exact mem_sdiff.mpr ⟨hl, ho⟩
  · intro a
    rw [supp a]
    refine ⟨(P a).last, List.mem_toFinset.mp (mem_sdiff.mp (P a).last_mem).1, ?_⟩
    rw [List.getLast?_eq_some_getLast (by exact List.ne_nil_of_mem (P a).walk.start_mem_support), Walk.getLast_support]
  · intro a b ne v hv hw
    rw [supp a] at hv
    rw [supp b] at hw
    exact Set.disjoint_left.mp (disjoint ne) hv hw

private theorem walk_until_set {K : SimpleGraph (Fin G.vertices)} {u v : Fin G.vertices}
    (p : K.Walk u v) (Z : Finset (Fin G.vertices)) (hv : v ∈ Z) :
    ∃ z ∈ Z, ∃ q : K.Walk u z, q.support ⊆ p.support ∧ ∀ x ∈ q.support, x ∈ Z → x = z := by
  classical
  induction p with
  | nil => exact ⟨_, hv, .nil, fun _ h => h, by simp⟩
  | @cons a b c adj p ih =>
    by_cases ha : a ∈ Z
    · exact ⟨a, ha, .nil, by simp, by simp⟩
    · obtain ⟨z, hz, q, sub, first⟩ := ih hv
      refine ⟨z, hz, .cons adj q, ?_, ?_⟩
      · intro x hx
        rw [Walk.support_cons, List.mem_cons] at hx ⊢
        exact hx.imp id (fun h => sub h)
      · intro x hx hZ
        rcases List.mem_cons.mp hx with rfl | hx
        · exact (ha hZ).elim
        · exact first x hx hZ

/-- The paths used in Graph Minors XXIII, (7.3)(ii), run from the new boundary
into the old one and can be stopped at the first vertex of the old boundary. -/
structure ExtensionRoutes (s t : Separation G) where
  target : t.boundary → s.boundary
  walk : ∀ a : t.boundary, (t.leftSkeletonAvoiding (∅ : Finset (Fin G.vertices))).Walk a.val (target a).val
  firstTarget : ∀ (a : t.boundary) x, x ∈ (walk a).support → x ∈ s.boundary → x = (target a).val
  disjoint : Pairwise fun i j => Disjoint {v | v ∈ (walk i).support} {v | v ∈ (walk j).support}

theorem ExtensionRoutes.target_injective {s t : Separation G} (P : s.ExtensionRoutes t) :
    Function.Injective P.target := by
  intro a b eq
  by_contra ne
  have hn := Set.disjoint_left.mp (P.disjoint ne) (P.walk a).end_mem_support
  apply hn
  change (P.target a).val ∈ (P.walk b).support
  rw [eq]
  exact (P.walk b).end_mem_support

theorem ExtensionRoutes.support_in_left {s t : Separation G} (P : s.ExtensionRoutes t)
    (a : t.boundary) {v : Fin G.vertices} (hv : v ∈ (P.walk a).support) : v ∈ t.leftVertices :=
  (Walk_support_leftSkeletonAvoiding (P.walk a) (mem_inter.mp a.property).1 (by simp) v hv).1

/-- A minimum-order extending separation has disjoint routes to the original
boundary, obtained by applying vertex Menger inside its left side. -/
theorem extensionRoutesOfMinOrder {theta : ℕ} (T : Tangle G theta) {s t : Separation G} (st : s ≤ t)
    (ht : t ∈ T.family) (minimal : ∀ p ∈ T.family, s ≤ p → t.order ≤ p.order) :
    Nonempty (s.ExtensionRoutes t) := by
  classical
  have targetIn : s.boundary ⊆ t.leftVertices := inter_subset_left.trans st.1
  have lower (p : Separation G) (pt : p ≤ t) (target : s.boundary ⊆ p.leftVertices) : t.order ≤ p.order := by
    by_contra! h
    have bound : (s.join p).boundary ⊆ p.boundary := by
      intro v hv
      obtain ⟨hl, hr⟩ := mem_inter.mp hv
      obtain ⟨hs, hp⟩ := mem_inter.mp hr
      exact mem_inter.mpr ⟨(mem_union.mp hl).elim (fun h => target (mem_inter.mpr ⟨h, hs⟩)) id, hp⟩
    have low : (s.join p).order < t.order := (card_le_card bound).trans_lt h
    exact (not_lt_of_ge (minimal _ (T.of_le (join_le st pt) ht (low.trans (T.bounded _ ht)))
      (s.le_join_left p))) low
  obtain ⟨P, start, disjoint⟩ := t.boundaryVertexPaths (X := ∅) (Z := s.boundary) (empty_subset _) targetIn
    (fun p pt _ right _ => lower p pt right)
  let origin (a : t.boundary) : ↥(t.boundary \ ∅) := ⟨a, by simp [a.property]⟩
  have origin_inj : Function.Injective origin := fun _ _ h =>
    Subtype.ext (congrArg (fun x : ↥(t.boundary \ ∅) => x.val) h)
  let initial (a : t.boundary) : (t.leftSkeletonAvoiding (∅ : Finset (Fin G.vertices))).Walk a.val
      (P (origin a)).last := (P (origin a)).walk.copy (start (origin a)) rfl
  have htarget (a : t.boundary) : (P (origin a)).last ∈ s.boundary := by
    simpa using (P (origin a)).last_mem
  choose z hz walks use first using fun a : t.boundary => walk_until_set (initial a) s.boundary (htarget a)
  refine ⟨⟨fun a => ⟨z a, hz a⟩, walks, first, ?_⟩⟩
  intro a b ne
  rw [Set.disjoint_left]
  intro v hv hw
  have left := use a hv
  have right := use b hw
  simp only [initial, Walk.support_copy] at left right
  exact Set.disjoint_left.mp (disjoint (origin_inj.ne ne)) left right

end Separation

namespace Tangle.Location

variable {Q : Type*} {rank theta h : ℕ} {G : MarkedHypergraph Q rank} {T : Tangle G theta}
  {J : Finset (Fin G.edges)} {X : Finset (Fin G.vertices)}

/-- From any location, a location with the same interface exists satisfying
all the disjoint path requirements in Graph Minors XXIII, (7.3)(iii). -/
theorem exists_location_with_boundaryPaths (available : Nonempty (T.Location J X h)) :
    ∃ L : T.Location J X h, L.HasBoundaryPaths := by
  obtain ⟨L, minimal⟩ := exists_location_with_no_smaller_separation available
  refine ⟨L, fun s hs => ?_⟩
  obtain ⟨e, he, minSeparation⟩ := minimal s hs
  exact ⟨e, he, s.boundaryPaths_of_no_smaller_separation (L.small s hs).2.1 (mem_inter.mp he).2 minSeparation⟩

end Tangle.Location
end ImmersionAssembly.RobertsonSeymour
