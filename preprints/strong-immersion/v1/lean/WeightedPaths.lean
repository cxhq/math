import MinimalBadSequence

namespace ImmersionAssembly

/-- A nonempty weighted path with vertices numbered from zero through
`length`. Link `i` joins vertices `i` and `i + 1`. -/
structure WeightedPath (W Q : Type*) where
  length : ℕ
  label : ℕ → Q
  weight : ℕ → W

namespace WeightedPath

variable {W Q : Type*}

section Comparison

variable [Preorder W] [Preorder Q]

/-- Comparison of two subpaths. Each link above a skipped interval is at
least as heavy as the source link the interval represents. -/
structure IntervalEmbedding (p q : WeightedPath W Q) (i j k l : ℕ) where
  position : ℕ → ℕ
  within : ∀ a, i ≤ a → a ≤ j → k ≤ position a ∧ position a ≤ l
  ordered : StrictMonoOn position (Set.Icc i j)
  labels : ∀ a, i ≤ a → a ≤ j → p.label a ≤ q.label (position a)
  gap : ∀ a b, i ≤ a → a < j → position a ≤ b → b < position (a + 1) → p.weight a ≤ q.weight b

def Compares (p q : WeightedPath W Q) : Prop :=
  Nonempty (IntervalEmbedding p q 0 p.length 0 q.length)

namespace IntervalEmbedding

variable {p q : WeightedPath W Q} {i j k l : ℕ}

def widenTarget (f : IntervalEmbedding p q i j k l) {k' l' : ℕ}
    (hk : k' ≤ k) (hl : l ≤ l') : IntervalEmbedding p q i j k' l' where
  position := f.position
  within a ha hb := ⟨hk.trans (f.within a ha hb).1, (f.within a ha hb).2.trans hl⟩
  ordered := f.ordered
  labels := f.labels
  gap := f.gap

/-- Join embeddings of adjacent intervals across a matched split. The host
split was chosen to be a lightest link of the entire host interval. -/
def join {x y : ℕ} (f : IntervalEmbedding p q i k x l)
    (g : IntervalEmbedding p q (k + 1) j (l + 1) y)
    (leftNonempty : i ≤ k) (rightNonempty : k + 1 ≤ j)
    (weight : p.weight k ≤ q.weight l)
    (minimum : ∀ b, x ≤ b → b < y → q.weight l ≤ q.weight b) :
    IntervalEmbedding p q i j x y where
  position a := if a ≤ k then f.position a else g.position a
  within a ha hb := by
    split
    · rename_i h
      have hq := f.within a ha h
      have yNonempty := g.within (k + 1) le_rfl rightNonempty
      exact ⟨hq.1, by omega⟩
    · rename_i h
      have hq := g.within a (by omega) hb
      have xNonempty := f.within i le_rfl leftNonempty
      exact ⟨by omega, hq.2⟩
  ordered := by
    intro a ha b hb hab
    obtain ⟨ha₀, ha₁⟩ : i ≤ a ∧ a ≤ j := ha
    obtain ⟨hb₀, hb₁⟩ : i ≤ b ∧ b ≤ j := hb
    by_cases h : a ≤ k
    · by_cases h' : b ≤ k
      · simpa only [if_pos h, if_pos h'] using f.ordered ⟨ha₀, h⟩ ⟨hb₀, h'⟩ hab
      · have left := (f.within a ha₀ h).2
        have right := (g.within b (by omega) hb₁).1
        simp only [if_pos h, if_neg h']
        exact left.trans_lt (lt_of_lt_of_le (Nat.lt_succ_self l) right)
    · have h' : ¬ b ≤ k := by omega
      simpa only [if_neg h, if_neg h'] using
        g.ordered ⟨by omega, ha₁⟩ ⟨by omega, hb₁⟩ hab
  labels a ha hb := by
    split
    · exact f.labels a ha ‹a ≤ k›
    · exact g.labels a (by omega) hb
  gap a b ha hb lower upper := by
    by_cases h : a < k
    · have h₁ : a ≤ k := h.le
      have h₂ : a + 1 ≤ k := h
      exact f.gap a b ha h (by simpa only [if_pos h₁] using lower)
        (by simpa only [if_pos h₂] using upper)
    · by_cases equal : a = k
      · subst a
        have left := (f.within k ha le_rfl).1
        have right := (g.within (k + 1) le_rfl rightNonempty).2
        have fromLeft : f.position k ≤ b := by simpa using lower
        have beforeRight : b < g.position (k + 1) := by simpa using upper
        exact weight.trans (minimum b (left.trans fromLeft) (beforeRight.trans_le right))
      · have h₁ : ¬ a ≤ k := by omega
        have h₂ : ¬ a + 1 ≤ k := by omega
        exact g.gap a b (by omega) hb (by simpa only [if_neg h₁] using lower)
          (by simpa only [if_neg h₂] using upper)

end IntervalEmbedding

end Comparison

variable {W Q : Type*} [LinearOrder W] [Preorder Q]

instance : Preorder (WeightedPath W Q) where
  le := Compares
  le_refl _ := ⟨⟨id, fun _ l r => ⟨l, r⟩, strictMono_id.strictMonoOn _,
    fun _ _ _ => le_rfl, fun _ _ _ _ l r => le_of_eq (by dsimp at l r; congr 1; omega)⟩⟩
  le_trans p q r pq qr := by
    obtain ⟨f⟩ := pq
    obtain ⟨g⟩ := qr
    refine ⟨⟨g.position ∘ f.position, ?_, ?_, ?_, ?_⟩⟩
    · intro a ha hb
      exact g.within _ (f.within a ha hb).1 (f.within a ha hb).2
    · intro a ha b hb ab
      exact g.ordered (f.within a ha.1 ha.2) (f.within b hb.1 hb.2) (f.ordered ha hb ab)
    · intro a ha hb
      exact (f.labels a ha hb).trans (g.labels _ (f.within a ha hb).1 (f.within a ha hb).2)
    · intro a d ha hb lo hi
      change g.position (f.position a) ≤ d at lo
      change d < g.position (f.position (a + 1)) at hi
      have upper := (f.within (a + 1) (by omega) hb).2
      let existsLink (b : ℕ) := f.position a ≤ b ∧ d < g.position (b + 1)
      have lt : f.position a < f.position (a + 1) :=
        f.ordered ⟨ha, hb.le⟩ ⟨by omega, hb⟩ (Nat.lt_succ_self _)
      have last : existsLink (f.position (a + 1) - 1) := by
        refine ⟨by omega, ?_⟩
        rwa [Nat.sub_add_cancel (show 1 ≤ f.position (a + 1) by omega)]
      have ex : ∃ b, existsLink b := ⟨_, last⟩
      classical
      let b := Nat.find ex
      have found : existsLink b := Nat.find_spec ex
      have bl : f.position a ≤ b := found.1
      have lastBound : b ≤ f.position (a + 1) - 1 := Nat.find_min' ex last
      have br : b < f.position (a + 1) := by omega
      have before : g.position b ≤ d := by
        by_cases eq : b = f.position a
        · exact eq.symm ▸ lo
        · by_contra! h
          have beforeB : b - 1 < b := by omega
          have larger : 1 ≤ b := by omega
          exact Nat.find_min ex beforeB
            ⟨by omega, by rwa [Nat.sub_add_cancel larger]⟩
      exact (f.gap a b ha hb bl br).trans (g.gap b d (by omega) (by omega) before found.2)

private def subpath (p : WeightedPath W Q) (start length : ℕ) : WeightedPath W Q :=
  ⟨length, fun i => p.label (start + i), fun i => p.weight (start + i)⟩

private theorem subpathEmbedding (p : WeightedPath W Q) {start length : ℕ}
    (inside : start + length ≤ p.length) : p.subpath start length ≤ p :=
  ⟨⟨fun i => start + i, fun _ _ _ => by dsimp [subpath] at *; omega,
    fun _ _ _ _ h => Nat.add_lt_add_left h _, fun _ _ _ => le_rfl,
    fun i j _ _ l r => by
      have eq : start + i = j := by omega
      simp [subpath, eq]⟩⟩

private def offset {p q : WeightedPath W Q} {a b k l : ℕ}
    (f : IntervalEmbedding (p.subpath a k) (q.subpath b l) 0 k 0 l) :
    IntervalEmbedding p q a (a + k) b (b + l) where
  position i := b + f.position (i - a)
  within i hi ht := by
    have h := f.within (i - a) (by omega) (by omega)
    exact ⟨by omega, by omega⟩
  ordered := by
    intro i hi j hj h
    obtain ⟨hil, hir⟩ : a ≤ i ∧ i ≤ a + k := hi
    obtain ⟨hjl, hjr⟩ : a ≤ j ∧ j ≤ a + k := hj
    exact Nat.add_lt_add_left (f.ordered ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)) _
  labels i hi ht := by
    have h := f.labels (i - a) (by omega) (by omega)
    simpa [subpath, Nat.add_sub_of_le hi] using h
  gap i j hi ht lo up := by
    have eq : i + 1 - a = i - a + 1 := by omega
    rw [eq] at up
    have h := f.gap (i - a) (j - b) (by omega) (by omega) (by omega) (by omega)
    simpa [subpath, Nat.add_sub_of_le hi, Nat.add_sub_of_le (show b ≤ j by omega)] using h

omit [Preorder Q] in
private theorem lightest (p : WeightedPath W Q) (positive : 0 < p.length) :
    ∃ k < p.length, ∀ b < p.length, p.weight k ≤ p.weight b := by
  obtain ⟨k, hk, minimum⟩ := (Finset.range p.length).exists_min_image p.weight
    ⟨0, Finset.mem_range.mpr positive⟩
  exact ⟨k, Finset.mem_range.mp hk, fun b hb => minimum b (Finset.mem_range.mpr hb)⟩

private noncomputable def split (p : WeightedPath W Q) (positive : 0 < p.length) : ℕ :=
  (p.lightest positive).choose

omit [Preorder Q] in
private theorem split_lt (p : WeightedPath W Q) (positive : 0 < p.length) :
    p.split positive < p.length := (p.lightest positive).choose_spec.1

omit [Preorder Q] in
private theorem split_min (p : WeightedPath W Q) (positive : 0 < p.length) :
    ∀ b < p.length, p.weight (p.split positive) ≤ p.weight b := (p.lightest positive).choose_spec.2

private noncomputable def children (p : WeightedPath W Q) : Finset (WeightedPath W Q) := by
  classical
  exact if h : 0 < p.length then
    {p.subpath 0 (p.split h), p.subpath (p.split h + 1) (p.length - (p.split h + 1))}
    else ∅

/-- Lemma 3.2 by minimal bad sequences, splitting at a lightest link.
The same proof allows any linearly ordered WQO of link weights. -/
theorem wqo (hw : WellQuasiOrdered ((· ≤ ·) : W → W → Prop))
    (hq : WellQuasiOrdered ((· ≤ ·) : Q → Q → Prop)) :
    WellQuasiOrdered (Compares : WeightedPath W Q → WeightedPath W Q → Prop) := by
  classical
  apply wqo_by_finite_child_assembly (fun p : WeightedPath W Q => p.length) children
  · intro p q hm
    by_cases h : 0 < p.length
    · have range := p.split_lt h
      rw [children, dif_pos h, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp only [subpath] <;> omega
    · simp [children, h] at hm
  · intro p q hm
    by_cases h : 0 < p.length
    · have range := p.split_lt h
      rw [children, dif_pos h, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact subpathEmbedding _ (by omega)
      · exact subpathEmbedding _ (by omega)
    · simp [children, h] at hm
  · intro f wqoChild
    obtain ⟨pick, single | many⟩ := Nat.exists_subseq_of_forall_mem_union
      (s := {i : ℕ | (f i).length = 0}) (t := {i : ℕ | 0 < (f i).length}) id
      (fun i => Nat.eq_zero_or_pos (f i).length)
    · obtain ⟨i, j, earlier, labels⟩ := hq (fun i => (f (pick i)).label 0)
      have zero : (f (pick i)).length = 0 := single i
      refine ⟨pick i, pick j, pick.strictMono earlier, ⟨⟨fun _ => 0, ?_, ?_, ?_, ?_⟩⟩⟩
      · exact fun _ _ _ => ⟨le_rfl, Nat.zero_le _⟩
      · intro a ha b hb hab
        have hi := hb.2
        omega
      · intro a _ ha
        have : a = 0 := by omega
        exact this.symm ▸ labels
      · intro a _ _ ha
        omega
    · let A (i : ℕ) := f (pick i)
      have pos (i : ℕ) : 0 < (A i).length := many i
      let k (i : ℕ) := (A i).split (pos i)
      let left (i : ℕ) : ChildSet children f :=
        ⟨(A i).subpath 0 (k i), pick i, by
          change _ ∈ children (A i)
          rw [children, dif_pos (pos i)]
          exact Finset.mem_insert_self _ _⟩
      let right (i : ℕ) : ChildSet children f :=
        ⟨(A i).subpath (k i + 1) ((A i).length - (k i + 1)), pick i,
          by
            change _ ∈ children (A i)
            rw [children, dif_pos (pos i)]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      obtain ⟨i, j, earlier, ⟨⟨hl⟩, hw', ⟨hr⟩⟩⟩ :=
        (wqoChild.prod (hw.prod wqoChild)) (fun i => (left i, (A i).weight (k i), right i))
      have l := offset hl
      have r := offset hr
      have hi := (A i).split_lt (many i)
      have hj := (A j).split_lt (many j)
      change k i < (A i).length at hi
      change k j < (A j).length at hj
      have l' : IntervalEmbedding (A i) (A j) 0 (k i) 0 (k j) := by
        simpa only [Nat.zero_add] using l
      have r' : IntervalEmbedding (A i) (A j) (k i + 1) (A i).length (k j + 1) (A j).length := by
        simpa only [Nat.add_sub_of_le hi, Nat.add_sub_of_le hj] using r
      have joined : IntervalEmbedding (A i) (A j) 0 (A i).length 0 (A j).length :=
        l'.join r' (Nat.zero_le _) hi hw' (fun b _ hb => (A j).split_min (pos j) b hb)
      exact ⟨pick i, pick j, pick.strictMono earlier, ⟨joined⟩⟩

end WeightedPath
end ImmersionAssembly
