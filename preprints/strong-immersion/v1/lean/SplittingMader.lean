import SplittingEven

/-!
# Mader's splitting theorem

An even centre degree allows repeated admissible splitting. For odd degree
at least five, attach three parallel edges to a new vertex. The original
incidences form a majority, so the even-degree splitting provides an
admissible pair of original edges.
-/

namespace ImmersionAssembly.Multigraph
namespace Splitting

open scoped Classical
open Finset

universe u v

variable {V : Type u} {E : Type v} (G : Multigraph V E) [Fintype E] {s : V}

private theorem degree_split (hl : G.Loopless) (p : G.SplitPair s) :
    G.incidenceDegree s = p.graph.incidenceDegree s + 2 := by
  have h := p.cut_card ({s} : Set V)ᶜ (by simp)
  have both : p.left ∈ ({s} : Set V)ᶜ ∧ p.right ∈ ({s} : Set V)ᶜ :=
    ⟨other_ne G hl p.first_joins, other_ne G hl p.second_joins⟩
  rw [if_pos both, cut_compl, cut_compl, cut_singleton_eq_degree hl,
    cut_singleton_eq_degree (p.loopless hl)] at h
  exact h

private theorem later_pair_admissible (p : G.SplitPair s) (hp : p.Admissible)
    (q : p.graph.SplitPair s) (hq : q.Admissible) (r : G.SplitPair s)
    (left : r.left = q.left) (right : r.right = q.right) : r.Admissible := by
  intro x y hx hy k before
  apply (r.preserves_cutBound_iff before).mpr
  intro X off hxX hyX sep
  rw [left] at hxX
  rw [right] at hyX
  have mid := hp x y hx hy k before
  have last := (q.preserves_cutBound_iff mid).mp (hq x y hx hy k mid)
    X off hxX hyX sep
  exact last.trans (p.cut_nonincreasing X)

/-- Some pair in a strict majority of the incidences at an even centre is admissible. -/
private theorem even_majority [Fintype V] (hl : G.Loopless) (safe : NoBridge G s)
    (even : Even (G.incidenceDegree s)) (A : Finset E) (sub : A ⊆ G.cut ∅ {s})
    (many : G.incidenceDegree s < 2 * A.card) :
    ∃ p : G.SplitPair s, p.Admissible ∧ p.first ∈ A ∧ p.second ∈ A := by
  suffices reduce : ∀ d : ℕ, ∀ {D : Type v} [Fintype D] (H : Multigraph V D)
      (A : Finset D), H.incidenceDegree s = d → H.Loopless → NoBridge H s →
      Even d → A ⊆ H.cut ∅ {s} → d < 2 * A.card →
      ∃ p : H.SplitPair s, p.Admissible ∧ p.first ∈ A ∧ p.second ∈ A from
    reduce _ G A rfl hl safe even sub many
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro D _ H A deg loop bridge parity sub many
    have size := Finset.card_le_card sub
    rw [cut_singleton_eq_degree loop, deg] at size
    have evenDegree : Even (H.incidenceDegree s) := deg.symm ▸ parity
    have big : 2 ≤ H.incidenceDegree s := by
      obtain ⟨m, hm⟩ := parity
      omega
    obtain ⟨p, hp⟩ := even_splitting H loop bridge big evenDegree
    by_cases h : p.first ∈ A ∧ p.second ∈ A
    · exact ⟨p, hp, h⟩
    let B := (A.erase p.first).erase p.second
    have retain (e : B) : e.val ∈ A ∧ e.val ≠ p.first ∧ e.val ≠ p.second := by
      have ⟨hs, rest⟩ := Finset.mem_erase.mp e.property
      have ⟨hf, he⟩ := Finset.mem_erase.mp rest
      exact ⟨he, hf, hs⟩
    let embed : B ↪ p.Edges :=
      ⟨fun e => Sum.inl ⟨e.val, (retain e).2⟩,
        fun a b he => by
          change (Sum.inl ⟨a.val, (retain a).2⟩ : p.Edges) = Sum.inl ⟨b.val, (retain b).2⟩ at he
          exact Subtype.ext (congrArg (fun e : p.RemainingEdges => e.val) (Sum.inl.inj he))⟩
    let A' := B.attach.map embed
    have cardA' : A'.card = B.card := by simp [A']
    have almost : A.card ≤ B.card + 1 := by
      by_cases first : p.first ∈ A
      · have second : p.second ∉ A := fun hs => h ⟨first, hs⟩
        have notMem : p.second ∉ A.erase p.first := fun hm => second (Finset.mem_of_mem_erase hm)
        rw [show B = (A.erase p.first).erase p.second from rfl, Finset.erase_eq_of_notMem notMem,
          Finset.card_erase_of_mem first]
        omega
      · have bound : A.card ≤ (insert p.second (A.erase p.second)).card :=
          Finset.card_le_card (fun e he => by
            by_cases same : e = p.second
            · exact same ▸ Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨same, he⟩))
        have upper := Finset.card_insert_le (s := A.erase p.second) (a := p.second)
        rw [show B = (A.erase p.first).erase p.second from rfl, Finset.erase_eq_of_notMem first]
        omega
    have sub' : A' ⊆ p.graph.cut ∅ {s} := by
      intro f hf
      obtain ⟨e, _, he⟩ := Finset.mem_map.mp hf
      subst f
      have he' := sub (retain e).1
      exact p.graph.mem_cut.mpr (H.mem_cut.mp he')
    have size' := Finset.card_le_card sub'
    rw [cut_singleton_eq_degree (p.loopless loop)] at size'
    have step := degree_split H loop p
    have many' : p.graph.incidenceDegree s < 2 * A'.card := by omega
    have even' : Even (p.graph.incidenceDegree s) := by
      obtain ⟨m, hm⟩ := parity
      exact ⟨m - 1, by omega⟩
    have large' : 2 ≤ p.graph.incidenceDegree s := by
      obtain ⟨m, hm⟩ := even'
      omega
    obtain ⟨q, hq, qa, qb⟩ := ih _ (by omega) p.graph A' rfl (p.loopless loop)
      (bridge_condition_split H loop bridge p hp large') even' sub' many'
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp qa
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp qb
    have ja : H.Joins a.val s q.left := by
      have hj := q.first_joins
      rw [← ha] at hj
      exact hj
    have jb : H.Joins b.val s q.right := by
      have hj := q.second_joins
      rw [← hb] at hj
      exact hj
    have different : a.val ≠ b.val := fun he => q.different
      (ha.symm.trans ((congrArg embed (Subtype.ext he)).trans hb))
    let r : H.SplitPair s := ⟨a.val, b.val, different, q.left, q.right, ja, jb⟩
    exact ⟨r, later_pair_admissible H p hp q hq r rfl rfl, (retain a).1, (retain b).1⟩

private def padded (s : V) : Multigraph (Option V) (E ⊕ Fin 3) where
  ends
    | .inl e => (some (G.tail e), some (G.head e))
    | .inr _ => (some s, none)

omit [Fintype E] in
private theorem padded_loopless (hl : G.Loopless) (s : V) : (padded G s).Loopless
  | .inl e => fun h => hl e (Option.some.inj h)
  | .inr _ => Option.some_ne_none s

private theorem padded_order (s : V) (X : Set (Option V)) :
    order (padded G s) X = order G (some ⁻¹' X) +
      if (some s ∈ X ↔ none ∈ X) then 0 else 3 := by
  let A := G.cut ∅ (some ⁻¹' X)
  let B : Finset (Fin 3) := if (some s ∈ X ↔ none ∈ X) then ∅ else Finset.univ
  have eq : (padded G s).cut ∅ X = A.disjSum B := by
    ext e
    cases e with
    | inl e =>
      simp only [Finset.inl_mem_disjSum, A, mem_cut, Set.mem_preimage]
      rfl
    | inr e =>
      have ht : (padded G s).tail (.inr e) = some s := rfl
      have hh : (padded G s).head (.inr e) = none := rfl
      by_cases h : some s ∈ X ↔ none ∈ X <;> simp [ht, hh, B, h]
  change ((padded G s).cut ∅ X).card = _
  rw [eq, Finset.card_disjSum]
  by_cases h : some s ∈ X ↔ none ∈ X <;> simp [A, B, h]

private theorem padded_noBridge (hb : NoBridge G s) : NoBridge (padded G s) (some s) := by
  intro X e he hi
  rw [padded_order]
  cases e with
  | inl e =>
    have cross : e ∈ G.cut ∅ (some ⁻¹' X) :=
      G.mem_cut.mpr ⟨Set.notMem_empty _, Set.notMem_empty _, ((padded G s).mem_cut.mp he).2.2⟩
    have inc : G.Incident e s := by
      change some (G.tail e) = some s ∨ some (G.head e) = some s at hi
      simpa only [Option.some.injEq, Incident] using hi
    exact (hb _ e cross inc).trans (Nat.le_add_right _ _)
  | inr e =>
    have cross : ¬ (some s ∈ X ↔ none ∈ X) := ((padded G s).mem_cut.mp he).2.2
    rw [if_neg cross]
    omega

private theorem padded_degree (hl : G.Loopless) (s : V) :
    (padded G s).incidenceDegree (some s) = G.incidenceDegree s + 3 := by
  rw [← cut_singleton_eq_degree (padded_loopless G hl s), ← cut_singleton_eq_degree hl]
  change order (padded G s) {some s} = order G {s} + 3
  have pre : some ⁻¹' ({some s} : Set (Option V)) = {s} := by ext x; simp
  rw [padded_order, pre]
  simp

omit [Fintype E] in
private theorem padded_join {e : E} {x : Option V}
    (h : (padded G s).Joins (.inl e) (some s) x) :
    ∃ v, G.Joins e s v ∧ some v = x := by
  rcases h with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · exact ⟨G.head e, Or.inl ⟨Option.some.inj ht, rfl⟩, hh⟩
  · exact ⟨G.tail e, Or.inr ⟨rfl, Option.some.inj hh⟩, ht⟩

private theorem odd_splitting [Fintype V] (hl : G.Loopless) (hb : NoBridge G s)
    (large : 3 < G.incidenceDegree s) (odd : Odd (G.incidenceDegree s)) :
    ∃ p : G.SplitPair s, p.Admissible := by
  let A := (G.cut ∅ ({s} : Set V)).map (Function.Embedding.inl : E ↪ E ⊕ Fin 3)
  have sub : A ⊆ (padded G s).cut ∅ {some s} := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
    change Sum.inl f ∈ (padded G s).cut ∅ {some s}
    have ht : (padded G s).tail (.inl f) = some (G.tail f) := rfl
    have hh : (padded G s).head (.inl f) = some (G.head f) := rfl
    simpa [ht, hh] using hf
  have card : A.card = G.incidenceDegree s := by
    rw [Finset.card_map, cut_singleton_eq_degree hl]
  have deg := padded_degree G hl s
  have even : Even ((padded G s).incidenceDegree (some s)) := by
    obtain ⟨n, hn⟩ := odd
    exact ⟨n + 2, by omega⟩
  obtain ⟨q, hq, ha, hb'⟩ := even_majority (padded G s) (padded_loopless G hl s)
    (padded_noBridge G hb) even A sub (by omega)
  obtain ⟨a, _, ea⟩ := Finset.mem_map.mp ha
  obtain ⟨b, _, eb⟩ := Finset.mem_map.mp hb'
  have ja := q.first_joins
  have jb := q.second_joins
  rw [← ea] at ja
  rw [← eb] at jb
  obtain ⟨x, hx, ex⟩ := padded_join G ja
  obtain ⟨y, hy, ey⟩ := padded_join G jb
  let p : G.SplitPair s := ⟨a, b, fun h => q.different (ea.symm.trans (h ▸ eb)), x, y, hx, hy⟩
  refine ⟨p, ?_⟩
  intro u w hu hw k before
  have lift : (padded G s).CutLinked (some u) (some w) k := by
    intro X huX hwX
    rw [show ((padded G s).cut ∅ X).card = order (padded G s) X from rfl, padded_order]
    exact (before (some ⁻¹' X) huX hwX).trans (Nat.le_add_right _ _)
  have after := hq (some u) (some w) (fun h => hu (Option.some.inj h))
    (fun h => hw (Option.some.inj h)) k lift
  apply (p.preserves_cutBound_iff before).mpr
  intro X hX hxX hyX sep
  let Y := some '' X
  have mem (z : V) : some z ∈ Y ↔ z ∈ X := by simp [Y]
  have noneOff : none ∉ Y := by simp [Y]
  have sOff : some s ∉ Y := fun h => hX ((mem s).mp h)
  have sep' : (some u ∈ Y ∧ some w ∉ Y) ∨ (some w ∈ Y ∧ some u ∉ Y) := by
    simpa only [mem] using sep
  have margin := (q.preserves_cutBound_iff lift).mp after Y sOff
    (ex ▸ (mem x).mpr hxX) (ey ▸ (mem y).mpr hyX) sep'
  change k + 2 ≤ order (padded G s) Y at margin
  have pre : some ⁻¹' Y = X := by ext z; exact mem z
  rw [padded_order, pre, if_pos (iff_of_false sOff noneOff), add_zero] at margin
  exact margin

end Splitting

/-- Mader's ordinary admissible splitting theorem at degree at least four. -/
theorem ordinarySplitting : OrdinarySplitting.{u, v} := by
  intro V E _ _ G s hl large safe
  rcases Nat.even_or_odd (G.incidenceDegree s) with even | odd
  · exact Splitting.even_splitting G hl safe (by omega) even
  · exact Splitting.odd_splitting G hl safe large odd

end ImmersionAssembly.Multigraph
