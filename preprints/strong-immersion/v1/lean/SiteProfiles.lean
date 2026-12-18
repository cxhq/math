import WeightedPaths
import EqualityLabels

namespace ImmersionAssembly

/-- A boundary entry is either an actual piece or the fixed endpoint symbol. -/
abbrev BoundaryEntry (A : Type*) := A ⊕ EqualityTag PUnit.{1}

theorem boundaryEntry_wqo {A : Type*} [Preorder A]
    (h : WellQuasiOrdered ((· ≤ ·) : A → A → Prop)) :
    WellQuasiOrdered ((· ≤ ·) : BoundaryEntry A → BoundaryEntry A → Prop) := by
  intro s
  obtain ⟨pick, left | right⟩ :=
    Nat.exists_subseq_of_forall_mem_union (s := Set.range (Sum.inl : A → BoundaryEntry A))
      (t := Set.range (Sum.inr : EqualityTag PUnit → BoundaryEntry A)) s
      (fun i => by cases s i with
        | inl a => exact Or.inl ⟨a, rfl⟩
        | inr b => exact Or.inr ⟨b, rfl⟩)
  · choose a ha using left
    obtain ⟨i, j, earlier, fits⟩ := h a
    exact ⟨pick i, pick j, pick.strictMono earlier, ha i ▸ ha j ▸ Sum.inl_le_inl_iff.mpr fits⟩
  · choose a ha using right
    have same : a 0 = a 1 := by cases a 0; cases a 1; rfl
    exact ⟨pick 0, pick 1, pick.strictMono (by decide), ha 0 ▸ ha 1 ▸
      Sum.inr_le_inr_iff.mpr (same ▸ le_rfl)⟩

/-- The four entries on each boundary and the ordinary capacity of each
intervening band, in the coordinates of Section 6.5. -/
structure SiteProfile (Q L R B : Type*) where
  bands : ℕ
  positive : 0 < bands
  site : Fin (bands + 1) → Q
  left : Fin bands → L
  right : Fin bands → R
  band : Fin bands → B
  ordinary : Fin bands → ℕ

namespace SiteProfile

variable {Q L R B : Type*} (p : SiteProfile Q L R B)

abbrev Node (Q L R B : Type*) := Q × BoundaryEntry R × BoundaryEntry L × BoundaryEntry B

def node (i : ℕ) : Node Q L R B :=
  let j : Fin (p.bands + 1) := ⟨min i p.bands, by omega⟩
  (p.site j,
    if h : 0 < i ∧ i ≤ p.bands then .inl (p.right ⟨i - 1, by omega⟩) else .inr ⟨⟨⟩⟩,
    if h : i < p.bands then .inl (p.left ⟨i, h⟩) else .inr ⟨⟨⟩⟩,
    if h : i < p.bands then .inl (p.band ⟨i, h⟩) else .inr ⟨⟨⟩⟩)

def path : WeightedPath ℕ (Node Q L R B) :=
  ⟨p.bands, p.node, fun i => if h : i < p.bands then p.ordinary ⟨i, h⟩ else 0⟩

variable [Preorder Q] [Preorder L] [Preorder R] [Preorder B]

/-- Each band faces the host bands between the images of its boundaries.
The three piece comparisons are read at the appropriate endpoint. -/
structure Match (p q : SiteProfile Q L R B) where
  boundary : Fin (p.bands + 1) ↪o Fin (q.bands + 1)
  first : boundary 0 = 0
  last : boundary (Fin.last p.bands) = Fin.last q.bands
  labels : ∀ i, p.site i ≤ q.site (boundary i)
  left : ∀ (i : Fin p.bands) (j : Fin q.bands), (boundary i.castSucc).val = j.val →
    p.left i ≤ q.left j
  right : ∀ (i : Fin p.bands) (j : Fin q.bands), (boundary i.succ).val = j.val + 1 →
    p.right i ≤ q.right j
  full : ∀ (i : Fin p.bands) (j : Fin q.bands), (boundary i.castSucc).val = j.val →
    p.band i ≤ q.band j
  capacity : ∀ (i : Fin p.bands) (j : Fin q.bands),
    (boundary i.castSucc).val ≤ j.val → j.val < (boundary i.succ).val → p.ordinary i ≤ q.ordinary j

omit [Preorder Q] [Preorder L] [Preorder R] [Preorder B] in
private theorem bounded_node (i : Fin (p.bands + 1)) :
    (p.node i.val).1 = p.site i := by
  have h : i.val ≤ p.bands := by have := i.isLt; omega
  simp [node, Nat.min_eq_left h]

variable {p}

def matchOfPath {q : SiteProfile Q L R B}
    (f : WeightedPath.IntervalEmbedding p.path q.path 0 p.bands 0 q.bands) : Match p q := by
  let bound (i : Fin (p.bands + 1)) : f.position i.val ≤ q.bands :=
    (f.within i.val (by omega) (by have := i.isLt; omega)).2
  let g : Fin (p.bands + 1) ↪o Fin (q.bands + 1) :=
    OrderEmbedding.ofStrictMono (fun i => ⟨f.position i.val, Nat.lt_succ_of_le (bound i)⟩) (by
      intro a b hab
      exact f.ordered ⟨by omega, by have := a.isLt; omega⟩
        ⟨by omega, by have := b.isLt; omega⟩ hab)
  have fits (i : Fin (p.bands + 1)) : p.node i.val ≤ q.node (g i).val :=
    f.labels i.val (by omega) (by have := i.isLt; omega)
  refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Fin.ext
    have h := (fits 0).2.1
    change (p.node 0).2.1 ≤ (q.node (g 0).val).2.1 at h
    have upper := bound 0
    change (g 0).val ≤ q.bands at upper
    change (g 0).val = 0
    by_contra hn
    have positive : 0 < (g 0).val := Nat.pos_of_ne_zero hn
    simp [node, positive, upper] at h
  · apply Fin.ext
    have h := (fits (Fin.last p.bands)).2.2.1
    change (p.node p.bands).2.2.1 ≤ (q.node (g (Fin.last p.bands)).val).2.2.1 at h
    have upper := bound (Fin.last p.bands)
    change (g (Fin.last p.bands)).val ≤ q.bands at upper
    change (g (Fin.last p.bands)).val = q.bands
    by_contra hn
    have lt : (g (Fin.last p.bands)).val < q.bands := by omega
    simp [node, lt] at h
  · intro i
    simpa only [p.bounded_node i, q.bounded_node (g i)] using (fits i).1
  · intro i j eq
    have h := (fits i.castSucc).2.2.1
    change (p.node i.val).2.2.1 ≤ (q.node (g i.castSucc).val).2.2.1 at h
    simpa [node, eq, i.isLt, j.isLt] using h
  · intro i j eq
    have h := (fits i.succ).2.1
    change (p.node (i.val + 1)).2.1 ≤ (q.node (g i.succ).val).2.1 at h
    have hi : i.val + 1 ≤ p.bands := i.isLt
    have hj : j.val + 1 ≤ q.bands := j.isLt
    simpa [node, eq, hi, hj] using h
  · intro i j eq
    have h := (fits i.castSucc).2.2.2
    change (p.node i.val).2.2.2 ≤ (q.node (g i.castSucc).val).2.2.2 at h
    simpa [node, eq, i.isLt, j.isLt] using h
  · intro i j left right
    have h := f.gap i.val j.val (by omega) i.isLt left right
    simpa [path, i.isLt, j.isLt] using h

theorem exists_match (hQ : WellQuasiOrdered ((· ≤ ·) : Q → Q → Prop))
    (hL : WellQuasiOrdered ((· ≤ ·) : L → L → Prop))
    (hR : WellQuasiOrdered ((· ≤ ·) : R → R → Prop))
    (hB : WellQuasiOrdered ((· ≤ ·) : B → B → Prop))
    (sequence : ℕ → SiteProfile Q L R B) :
    ∃ i j, i < j ∧ Nonempty (Match (sequence i) (sequence j)) := by
  have hw : WellQuasiOrdered ((· ≤ ·) : Node Q L R B → Node Q L R B → Prop) :=
    hQ.prod ((boundaryEntry_wqo hR).prod ((boundaryEntry_wqo hL).prod (boundaryEntry_wqo hB)))
  obtain ⟨i, j, earlier, ⟨f⟩⟩ :=
    WeightedPath.wqo wellQuasiOrdered_le hw (fun i => (sequence i).path)
  exact ⟨i, j, earlier, ⟨matchOfPath f⟩⟩

end SiteProfile
end ImmersionAssembly
