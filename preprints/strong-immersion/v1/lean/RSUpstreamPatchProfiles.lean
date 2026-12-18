import GraphMinor.GM20.Codes
import EqualityLabels

namespace ImmersionAssembly.RobertsonSeymour.UpstreamProfiles

open GraphMinor.GM04 GraphMinor.GM20 Set

variable {α β : Type*}

private theorem positions_of_self {k : ℕ} (m : List α) (nodup : m.Nodup) :
    marchCode k m m = {p | p.1 = p.2 ∧ p.1.val < m.length} := by
  classical
  ext p
  constructor
  · rintro ⟨x, h₁, h₂⟩
    obtain ⟨i, eq₁⟩ := List.getElem?_eq_some_iff.mp h₁
    obtain ⟨j, eq₂⟩ := List.getElem?_eq_some_iff.mp h₂
    have same : (⟨p.1.val, i⟩ : Fin m.length) = ⟨p.2.val, j⟩ := nodup.getEquiv.injective
      (Subtype.ext (eq₁.trans eq₂.symm))
    exact ⟨Fin.ext (congrArg (fun i : Fin m.length => i.val) same), i⟩
  · rintro ⟨same, i⟩
    have h := List.getElem?_eq_getElem (l := m) i
    refine ⟨m[p.1.val], h, ?_⟩
    rw [← same]
    exact h

/-- The patch code taken in the edge's own march suffices to transport
its entire set of groupings to another patch with the same code. -/
theorem mapsTo_of_same_patchCode {k : ℕ} {m m' : List α} {Δ Δ' : Patch α}
    (bounded : m.length ≤ k) (arity : m.length = m'.length) (nodup : m.Nodup) (nodup' : m'.Nodup)
    (verts : Δ.verts = {v | v ∈ m}) (verts' : Δ'.verts = {v | v ∈ m'})
    (code : patchCode k m Δ = patchCode k m' Δ') :
    MapsTo (marchMapSubgraph m m') Δ.groupings Δ'.groupings := by
  apply mapsTo_of_code bounded (arity ▸ bounded) nodup nodup' (fun _ h => h) (fun _ h => h) verts verts' _ code
  rw [positions_of_self m nodup, positions_of_self m' nodup', arity]

private theorem corresponds_mem {m : List α} {m' : List β} {x : α} {y : β}
    (h : MarchCorresponds m m' x y) : x ∈ m ∧ y ∈ m' := by
  obtain ⟨i, hi, hi', rfl, rfl⟩ := h
  exact ⟨List.getElem_mem hi, List.getElem_mem hi'⟩

/-- Ordered equal-arity free patches need no tag. The march bijection
preserves the vertex set and the equivalence classes of a grouping. -/
theorem mapsTo_of_free_target {m : List α} {m' : List β} {Δ : Patch α} {Δ' : Patch β}
    (arity : m.length = m'.length) (nodup : m.Nodup) (nodup' : m'.Nodup)
    (verts : Δ.verts = {v | v ∈ m}) (verts' : Δ'.verts = {v | v ∈ m'}) (free : Δ'.IsFree) :
    MapsTo (marchMapSubgraph m m') Δ.groupings Δ'.groupings := by
  intro δ hδ
  let E := marchEquiv nodup nodup' arity
  have δverts : δ.verts = {x | x ∈ m} := (Δ.verts_eq δ hδ).trans verts
  have old := (isGrouping_iff.mp (Δ.isGrouping δ hδ)).2
  have forward {x : α} {y : β} (h : MarchCorresponds m m' x y) :
      E ⟨x, (corresponds_mem h).1⟩ = ⟨y, (corresponds_mem h).2⟩ :=
    (marchEquiv_apply_iff nodup nodup' arity _ _).mpr h
  have sameSource {x z : α} {y : β} (h : MarchCorresponds m m' x y) (h' : MarchCorresponds m m' z y) : x = z := by
    have same : E ⟨x, (corresponds_mem h).1⟩ = E ⟨z, (corresponds_mem h').1⟩ :=
      (forward h).trans (forward h').symm
    exact congrArg Subtype.val (E.injective same)
  have sameTarget {x : α} {y z : β} (h : MarchCorresponds m m' x y) (h' : MarchCorresponds m m' x z) : y = z :=
    congrArg Subtype.val ((forward h).symm.trans (forward h'))
  have exactVerts : (marchMapSubgraph m m' δ).verts = Δ'.verts := by
    ext y
    rw [verts']
    constructor
    · rintro ⟨x, hx, corr⟩
      exact (corresponds_mem corr).2
    · intro hy
      let x := E.symm ⟨y, hy⟩
      exact ⟨x.val, by rw [δverts]; exact x.property,
        (marchEquiv_apply_iff nodup nodup' arity x ⟨y, hy⟩).mp (E.apply_symm_apply ⟨y, hy⟩)⟩
  apply free _ _ exactVerts
  refine isGrouping_iff.mpr ⟨exactVerts.le, ?_⟩
  rintro a b c ne ⟨_, x, y, xa, yb, xy⟩ ⟨_, w, z, wb, zc, wz⟩
  have eq := sameSource yb wb
  subst w
  have distinct : x ≠ z := fun e => ne (sameTarget (e ▸ xa) zc)
  exact ⟨ne, x, z, xa, zc, old x y z distinct xy wz⟩

/-- Store the profile of a patch as a finite, isolated label coordinate. -/
abbrev PatchProfile (k : ℕ) := Set (Set (Fin k) × Set (Fin k × Fin k))

abbrev ProfileLabel (L : Type*) (k : ℕ) := L × EqualityTag (PatchProfile k)

theorem profileLabel_wqo {L : Type*} [Preorder L] (k : ℕ)
    (wqo : WellQuasiOrdered ((· ≤ ·) : L → L → Prop)) :
    WellQuasiOrdered ((· ≤ ·) : ProfileLabel L k → ProfileLabel L k → Prop) := by
  classical
  exact wqo.prod (Finite.wellQuasiOrdered _)

def withFreeProfile {L : Type*} {k : ℕ} (q : L) : ProfileLabel L k := (q, ⟨∅⟩)

def withPatchProfile {L : Type*} {k : ℕ} (q : L) (march : List α) (Δ : Patch α) : ProfileLabel L k :=
  (q, ⟨patchCode k march Δ⟩)

theorem same_profile_of_comparison {L : Type*} [Preorder L] {k : ℕ} {a b : ProfileLabel L k}
    (ordered : a ≤ b) : a.2.value = b.2.value := (EqualityTag.le_iff _ _).mp ordered.2

/-- Adding the constant free marker coordinate preserves label comparisons. -/
def withFreeProfileHom {L : Type*} [Preorder L] (k : ℕ) : L →o ProfileLabel L k where
  toFun := withFreeProfile
  monotone' := fun _ _ h => ⟨h, le_rfl⟩

end ImmersionAssembly.RobertsonSeymour.UpstreamProfiles
