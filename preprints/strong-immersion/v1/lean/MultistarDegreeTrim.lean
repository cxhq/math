import MaderSplit
import MultistarShortPaths

namespace ImmersionAssembly.Multigraph

open Finset
open scoped Classical

universe u v

variable {V : Type u} {E : Type v} {G : Multigraph V E} {c : V} {q : ℕ} {site : Fin q ↪ V}

namespace ShortArm

def terminal : G.ShortArm c → V
  | .direct u _ _ => u
  | .through _ u _ _ _ _ => u

def middle : G.ShortArm c → Option V
  | .direct _ _ _ => none
  | .through v _ _ _ _ _ => some v

def first : G.ShortArm c → E
  | .direct _ e _ => e
  | .through _ _ e _ _ _ => e

theorem terminal_mem (a : G.ShortArm c) : a.terminal ∈ a.vertices := by
  cases a <;> simp [terminal, vertices]

theorem first_mem (a : G.ShortArm c) : a.first ∈ a.edges := by
  cases a <;> simp [first, edges]

theorem first_joins_of_middle (a : G.ShortArm c) {v : V} (hv : a.middle = some v) :
    G.Joins a.first c v := by
  cases a with
  | direct => simp [middle] at hv
  | through w t e f hj hv' =>
    obtain rfl : w = v := Option.some.inj hv
    exact hj

theorem touches_middle (a : G.ShortArm c) {u : V} {e : E} (he : e ∈ a.edges)
    (hu : G.Incident e u) (offCenter : u ≠ c) (offTerminal : u ≠ a.terminal) : a.middle = some u := by
  cases a with
  | direct v f hj =>
    obtain rfl := Finset.mem_singleton.mp he
    exact False.elim ((hj.incident_iff.mp hu).elim offCenter offTerminal)
  | through w v f g first second =>
    rcases Finset.mem_insert.mp he with rfl | he
    · exact congrArg some ((first.incident_iff.mp hu).resolve_left offCenter).symm
    · obtain rfl := Finset.mem_singleton.mp he
      exact congrArg some ((second.incident_iff.mp hu).resolve_right offTerminal).symm

/-- Rename an arm that avoids the two split edges. -/
private def retain {x : V} (p : G.SplitPair x) (a : G.ShortArm c)
    (avoids : ∀ e ∈ a.edges, e ≠ p.first ∧ e ≠ p.second) : p.graph.ShortArm c := by
  cases a with
  | direct v e hj => exact .direct v (.inl ⟨e, avoids e (Finset.mem_singleton_self e)⟩) hj
  | through v u e f first second =>
    exact .through v u (.inl ⟨e, avoids e (Finset.mem_insert_self _ _)⟩)
      (.inl ⟨f, avoids f (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩) first second

private theorem retain_terminal {x : V} (p : G.SplitPair x) (a : G.ShortArm c)
    (avoids : ∀ e ∈ a.edges, e ≠ p.first ∧ e ≠ p.second) :
    (a.retain p avoids).terminal = a.terminal := by cases a <;> rfl

private theorem retain_middle {x : V} (p : G.SplitPair x) (a : G.ShortArm c)
    (avoids : ∀ e ∈ a.edges, e ≠ p.first ∧ e ≠ p.second) :
    (a.retain p avoids).middle = a.middle := by cases a <;> rfl

private theorem retain_edges {x : V} (p : G.SplitPair x) (a : G.ShortArm c)
    (avoids : ∀ e ∈ a.edges, e ≠ p.first ∧ e ≠ p.second) (e : p.RemainingEdges) :
    Sum.inl e ∈ (a.retain p avoids).edges ↔ e.val ∈ a.edges := by
  cases a <;> simp [retain, edges, Subtype.ext_iff]

private theorem retain_noNew {x : V} (p : G.SplitPair x) (a : G.ShortArm c)
    (avoids : ∀ e ∈ a.edges, e ≠ p.first ∧ e ≠ p.second)
    (e : Subtype (fun _ : Unit => p.left ≠ p.right)) :
    Sum.inr e ∉ (a.retain p avoids).edges := by
  cases a <;> simp [retain, edges]

end ShortArm

/-- The properties of a peeled cover needed for the bounded-degree reduction.
The parameters bound unused incidences and terminal degrees respectively. -/
structure PeeledShortArmCover (G : Multigraph V E) (c : V) {q : ℕ} (site : Fin q ↪ V)
    (b k : ℕ) where
  size : ℕ
  arm : Fin size → G.ShortArm c
  disjoint : Pairwise (fun i j => Disjoint ((arm i).edges : Set E) ((arm j).edges : Set E))
  terminal : ∀ i, (arm i).terminal ∈ Set.range site
  active : ∀ j, ∃ i, (arm i).terminal = site j
  offMiddle : ∀ i v, (arm i).middle = some v → v ∉ insert c (Set.range site)
  unused_hits_site : ∀ e, (∀ i, e ∉ (arm i).edges) → ∃ j, G.Incident e (site j)
  unused_le : ∀ v, v ≠ c → v ∉ Set.range site →
    Nat.card {e : E // G.Incident e v ∧ ∀ i, e ∉ (arm i).edges} ≤ b
  site_degree : ∀ j, Nat.card {e : E // G.Incident e (site j)} ≤ k

namespace PeeledShortArmCover

variable {b k : ℕ} (A : G.PeeledShortArmCover c site b k)

/-- Forget the extra invariants used for degree trimming. -/
noncomputable def toShortArmCover : G.ShortArmCover c where
  size := A.size
  arm := A.arm
  disjoint := A.disjoint
  covers := by
    intro e
    by_cases used : ∃ i, e ∈ (A.arm i).edges
    · obtain ⟨i, hi⟩ := used
      cases eq : A.arm i with
      | direct u f hj =>
        rw [eq] at hi
        obtain rfl := Finset.mem_singleton.mp hi
        exact Or.inl hj.left
      | through v u f g first second =>
        rw [eq] at hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact Or.inl first.left
        · obtain rfl := Finset.mem_singleton.mp hi
          exact Or.inr ⟨i, u, by simp [eq, ShortArm.vertices], second.right⟩
    · obtain ⟨j, hj⟩ := A.unused_hits_site e (fun i hi => used ⟨i, hi⟩)
      obtain ⟨i, eq⟩ := A.active j
      exact Or.inr ⟨i, site j, eq ▸ (A.arm i).terminal_mem, hj⟩

private theorem card_filter_eq_nat_card {X : Type*} [Fintype X] (prop : X → Prop) [DecidablePred prop] :
    (Finset.univ.filter prop).card = Nat.card {x : X // prop x} := by
  let eqv : (Finset.univ.filter prop : Finset X) ≃ {x : X // prop x} :=
    Equiv.subtypeEquivProp (funext fun x => propext (by simp))
  rw [← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe]

include A in
private theorem degree_bound [Fintype E] {v : V} (offCenter : v ≠ c) (offSite : v ∉ Set.range site) :
    Nat.card {e : E // G.Incident e v} ≤ b + 2 * Nat.card {e : E // G.Joins e v c} := by
  let unused := Finset.univ.filter (fun e => G.Incident e v ∧ ∀ i, e ∉ (A.arm i).edges)
  let through := (Finset.univ : Finset (Fin A.size)).filter (fun i => (A.arm i).middle = some v)
  let used := through.biUnion (fun i => (A.arm i).edges)
  have all_incident : (Finset.univ.filter (fun e => G.Incident e v)) ⊆ unused ∪ used := by
    intro e he
    have inc := (Finset.mem_filter.mp he).2
    by_cases h : ∃ i, e ∈ (A.arm i).edges
    · obtain ⟨i, hi⟩ := h
      have offTerminal : v ≠ (A.arm i).terminal := fun eq => offSite (eq.symm ▸ A.terminal i)
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (A.arm i).touches_middle hi inc offCenter offTerminal⟩, hi⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, inc, fun i hi => h ⟨i, hi⟩⟩))
  have hUnused : unused.card ≤ b := by
    exact (card_filter_eq_nat_card _).trans_le (A.unused_le v offCenter offSite)
  have hUsed : used.card ≤ 2 * through.card := by
    calc
      used.card ≤ ∑ i ∈ through, (A.arm i).edges.card := card_biUnion_le
      _ ≤ ∑ _ ∈ through, 2 := sum_le_sum fun i _ => by
        cases A.arm i with
        | direct => simp [ShortArm.edges]
        | through => exact Finset.card_le_two
      _ = 2 * through.card := by simp [Nat.mul_comm]
  have hThrough : through.card ≤ Nat.card {e : E // G.Joins e v c} := by
    let bundle := Finset.univ.filter (fun e => G.Joins e v c)
    let map (i : through) : bundle := ⟨(A.arm i.val).first, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((A.arm i.val).first_joins_of_middle ((Finset.mem_filter.mp i.property).2)).symm⟩⟩
    have inj : Function.Injective map := by
      intro i j eq
      by_contra h
      have different : i.val ≠ j.val := fun h' => h (Subtype.ext h')
      have same : (A.arm i.val).first = (A.arm j.val).first := congrArg Subtype.val eq
      exact Set.disjoint_left.mp (A.disjoint different) (A.arm i.val).first_mem
        (same.symm ▸ (A.arm j.val).first_mem)
    have bound := Fintype.card_le_of_injective map inj
    rw [Fintype.card_coe, Fintype.card_coe] at bound
    rw [card_filter_eq_nat_card (fun e : E => G.Joins e v c)] at bound
    exact bound
  calc
    Nat.card {e : E // G.Incident e v} = (Finset.univ.filter (fun e => G.Incident e v)).card :=
      (card_filter_eq_nat_card _).symm
    _ ≤ (unused ∪ used).card := card_le_card all_incident
    _ ≤ unused.card + used.card := card_union_le _ _
    _ ≤ b + 2 * Nat.card {e : E // G.Joins e v c} := by omega

private theorem exists_through_of_high [Fintype E] {v : V} (offCenter : v ≠ c) (offSite : v ∉ Set.range site)
    (high : 2 * k + b < Nat.card {e : E // G.Incident e v}) :
    ∃ i, (A.arm i).middle = some v := by
  by_contra! h
  have unused (e : E) (he : G.Incident e v) (i : Fin A.size) : e ∉ (A.arm i).edges := by
    intro hi
    exact h i ((A.arm i).touches_middle hi he offCenter (fun eq => offSite (eq.symm ▸ A.terminal i)))
  let map (e : {e : E // G.Incident e v}) : {e : E // G.Incident e v ∧ ∀ i, e ∉ (A.arm i).edges} :=
    ⟨e.val, e.property, unused e.val e.property⟩
  have injective : Function.Injective map := by
    intro e f eq
    apply Subtype.ext
    exact congrArg (fun x : {e : E // G.Incident e v ∧ ∀ i, e ∉ (A.arm i).edges} => x.val) eq
  have lower := Nat.card_le_card_of_injective map injective
  have bound := A.unused_le v offCenter offSite
  omega

private theorem exists_split_through [Finite E] {x u : V} {e f : E} (i : Fin A.size)
    (first : G.Joins e c x) (second : G.Joins f x u)
    (oldArm : A.arm i = .through x u e f first second) (outside : c ∉ Set.range site) :
    ∃ p : G.SplitPair x, p.left = c ∧ p.right = u ∧
      Nonempty (p.graph.PeeledShortArmCover c site b k) := by
  have internal : x ∉ insert c (Set.range site) := A.offMiddle i x (by simp [oldArm, ShortArm.middle])
  have terminal : u ∈ Set.range site := by simpa [oldArm, ShortArm.terminal] using A.terminal i
  have c_ne_u : c ≠ u := fun h => outside (h.symm ▸ terminal)
  have ce_ne_f : e ≠ f := by
    intro eq
    exact outside (((second.incident_iff.mp (eq ▸ first.left)).resolve_left
      (fun h => internal (Set.mem_insert_iff.mpr (Or.inl h.symm)))).symm ▸ terminal)
  let p : G.SplitPair x := ⟨e, f, ce_ne_f, c, u, first.symm, second⟩
  let fresh : p.Edges := .inr ⟨(), c_ne_u⟩
  have avoids (j : Fin A.size) (ne : j ≠ i) (g : E) (hg : g ∈ (A.arm j).edges) :
      g ≠ p.first ∧ g ≠ p.second := by
    constructor <;> intro eq
    · exact Set.disjoint_left.mp (A.disjoint ne) hg (eq.symm ▸ (by simp [oldArm, ShortArm.edges, p]))
    · exact Set.disjoint_left.mp (A.disjoint ne) hg (eq.symm ▸ (by simp [oldArm, ShortArm.edges, p]))
  let arm (j : Fin A.size) : p.graph.ShortArm c :=
    if eq : j = i then .direct u fresh (Or.inl ⟨rfl, rfl⟩)
    else (A.arm j).retain p (avoids j eq)
  have new_terminal (j : Fin A.size) : (arm j).terminal = (A.arm j).terminal := by
    by_cases h : j = i
    · simp [arm, h, oldArm, ShortArm.terminal]
    · simp [arm, h, ShortArm.retain_terminal]
  have usedRetained (j : Fin A.size) (g : p.RemainingEdges) :
      Sum.inl g ∈ (arm j).edges ↔ g.val ∈ (A.arm j).edges := by
    by_cases h : j = i
    · have h₁ : g.val ≠ e := g.property.1
      have h₂ : g.val ≠ f := g.property.2
      simp [arm, h, oldArm, fresh, ShortArm.edges, h₁, h₂]
    · simp [arm, h, ShortArm.retain_edges]
  have usedNew (j : Fin A.size) (g : Subtype (fun _ : Unit => p.left ≠ p.right)) :
      Sum.inr g ∈ (arm j).edges ↔ j = i := by
    by_cases h : j = i
    · have eq : (Sum.inr g : p.Edges) = fresh := congrArg Sum.inr (Subsingleton.elim _ _)
      simp [arm, h, ShortArm.edges, eq]
    · simp [arm, h, ShortArm.retain_noNew]
  refine ⟨p, rfl, rfl,
    ⟨{ size := A.size
       arm := arm
       disjoint := ?_
       terminal := fun j => new_terminal j ▸ A.terminal j
       active := ?_
       offMiddle := ?_
       unused_hits_site := ?_
       unused_le := ?_
       site_degree := ?_ }⟩⟩
  · intro j l ne
    rw [Set.disjoint_left]
    intro g hj hl
    cases g with
    | inl g => exact Set.disjoint_left.mp (A.disjoint ne) ((usedRetained j g).mp hj) ((usedRetained l g).mp hl)
    | inr g => exact ne (((usedNew j g).mp hj).trans ((usedNew l g).mp hl).symm)
  · intro j
    obtain ⟨l, hl⟩ := A.active j
    exact ⟨l, (new_terminal l).trans hl⟩
  · intro j v hj
    by_cases h : j = i
    · simp [arm, h, ShortArm.middle] at hj
    · exact A.offMiddle j v (by simpa [arm, h, ShortArm.retain_middle] using hj)
  · intro g unused
    cases g with
    | inl g => exact A.unused_hits_site g.val (fun j hj => unused j ((usedRetained j g).mpr hj))
    | inr g => exact False.elim (unused i ((usedNew i g).mpr rfl))
  · intro v hvc hvs
    let project (g : {g : p.Edges // p.graph.Incident g v ∧ ∀ j, g ∉ (arm j).edges}) :
        {g : E // G.Incident g v ∧ ∀ j, g ∉ (A.arm j).edges} := by
      rcases g with ⟨g, inc, unused⟩
      cases g with
      | inl old => exact ⟨old.val, inc, fun j hj => unused j ((usedRetained j old).mpr hj)⟩
      | inr new => exact (unused i ((usedNew i new).mpr rfl)).elim
    have project_injective : Function.Injective project := by
      rintro ⟨g, gi, hg⟩ ⟨l, li, hl⟩ eq
      cases g with
      | inl g =>
        cases l with
        | inl l =>
          have same : g.val = l.val := congrArg
            (fun x : {g : E // G.Incident g v ∧ ∀ j, g ∉ (A.arm j).edges} => x.val) eq
          exact Subtype.ext (congrArg Sum.inl (Subtype.ext same))
        | inr l => exact (hl i ((usedNew i l).mpr rfl)).elim
      | inr g => exact (hg i ((usedNew i g).mpr rfl)).elim
    exact (Nat.card_le_card_of_injective project project_injective).trans (A.unused_le v hvc hvs)
  · intro j
    let project (g : {g : p.Edges // p.graph.Incident g (site j)}) : {g : E // G.Incident g (site j)} := by
      rcases g with ⟨g, hi⟩
      cases g with
      | inl g => exact ⟨g.val, hi⟩
      | inr g =>
        have endEq : u = site j := hi.resolve_left (fun h => outside ⟨j, h.symm⟩)
        exact ⟨f, endEq ▸ second.right⟩
    have project_injective : Function.Injective project := by
      rintro ⟨g, hg⟩ ⟨l, hl⟩ eq
      cases g with
      | inl g =>
        cases l with
        | inl l =>
          have same : g.val = l.val := congrArg (fun x : {g : E // G.Incident g (site j)} => x.val) eq
          exact Subtype.ext (congrArg Sum.inl (Subtype.ext same))
        | inr l => exact (g.property.2 (congrArg (fun x : {g : E // G.Incident g (site j)} => x.val) eq)).elim
      | inr g =>
        cases l with
        | inl l => exact (l.property.2 (congrArg (fun x : {g : E // G.Incident g (site j)} => x.val) eq.symm)).elim
        | inr l => exact Subtype.ext (congrArg Sum.inr (Subsingleton.elim g l))
    exact (Nat.card_le_card_of_injective project project_injective).trans (A.site_degree j)

/-- A split removes two edge copies and creates at most one. -/
theorem split_edge_card_lt [Fintype E] {x : V} (p : G.SplitPair x) [Fintype p.Edges] :
    Fintype.card p.Edges < Fintype.card E := by
  let includeEdge : p.Edges → E
    | .inl edge => edge.val
    | .inr _ => p.first
  have injective : Function.Injective includeEdge := by
    intro e f eq
    cases e with
    | inl e =>
      cases f with
      | inl f => exact congrArg Sum.inl (Subtype.ext eq)
      | inr f => exact (e.property.1 eq).elim
    | inr e =>
      cases f with
      | inl f => exact (f.property.1 eq.symm).elim
      | inr f => exact congrArg Sum.inr (Subsingleton.elim e f)
  apply Fintype.card_lt_of_injective_not_surjective includeEdge injective
  intro h
  obtain ⟨e, he⟩ := h p.second
  cases e with
  | inl e => exact e.property.2 he
  | inr e => exact p.different he

include A in
/-- Split short arms at high-degree inner vertices until local path packing
applies. Splits keep the terminal linkage and expand through unmarked vertices. -/
theorem extractUniform [Fintype V] [Fintype E] {n : ℕ}
    (hl : G.Loopless) (outside : c ∉ Set.range site)
    (linked : ∀ i S, c ∈ S → site i ∉ S → k ≤ (G.cut ∅ S).card)
    (size : n * (2 * k + b + 1) ^ (2 * (8 * k + 6)) ≤ q) :
    ∃ ray : Fin n ↪ Fin q, Nonempty (G.UniformTerminalFan c (ray.trans site) k) := by
  classical
  suffices reduce : ∀ m : ℕ, ∀ {F : Type v} [Fintype F] (H : Multigraph V F),
      Fintype.card F = m → H.PeeledShortArmCover c site b k → H.Loopless →
      (∀ i S, c ∈ S → site i ∉ S → k ≤ (H.cut ∅ S).card) →
      ∃ ray : Fin n ↪ Fin q, Nonempty (H.UniformTerminalFan c (ray.trans site) k) from
    reduce _ G rfl A hl linked
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro F _ H heq A' hl' linked'
    by_cases bounded : ∀ x, x ≠ c → Nat.card {e : F // H.Incident e x} ≤ 2 * k + b
    · exact A'.toShortArmCover.uniformTerminalFan site hl' outside bounded linked' size
    · push Not at bounded
      obtain ⟨x, offCenter, high⟩ := bounded
      have offSite : x ∉ Set.range site := by
        rintro ⟨j, rfl⟩
        have bound := A'.site_degree j
        omega
      have bundle := A'.degree_bound offCenter offSite
      have bundleSize : k + 1 ≤ Nat.card {e : F // H.Joins e x c} := by omega
      obtain ⟨i, hi⟩ := A'.exists_through_of_high offCenter offSite high
      rcases armEq : A'.arm i with _ | ⟨middle, terminal, first, second, hfirst, hsecond⟩
      · simp [armEq, ShortArm.middle] at hi
      have eq : middle = x := by simpa [armEq, ShortArm.middle] using hi
      subst middle
      obtain ⟨p, left, right, ⟨new⟩⟩ := A'.exists_split_through i hfirst hsecond armEq outside
      have fewer : Fintype.card p.Edges < m := heq ▸ split_edge_card_lt p
      have distinct : p.left ≠ p.right := by
        rw [left, right]
        exact fun h => outside (h.symm ▸ (by simpa [armEq, ShortArm.terminal] using A'.terminal i))
      have noLoss (j : Fin q) := p.preserves_cutBound_of_parallel distinct (left.symm ▸ bundleSize) (linked' j)
      obtain ⟨ray, ⟨fan⟩⟩ := ih _ fewer p.graph rfl new (p.loopless hl') noLoss
      have offBranch : x ∉ insert c (Set.range site) := fun h =>
        (Set.mem_insert_iff.mp h).elim offCenter offSite
      let expand := p.relativeImmersion hl' offBranch
      have pathSites : insert c (Set.range (ray.trans site)) ⊆ insert c (Set.range site) := by
        rintro y (rfl | ⟨j, rfl⟩)
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ ⟨ray j, rfl⟩
      have sameCenter : expand.vertex c = c := rfl
      have sameSites : (ray.trans site).trans expand.vertex = ray.trans site := rfl
      refine ⟨ray, ?_⟩
      rw [← sameCenter, ← sameSites]
      exact ⟨expand.liftUniformTerminalFan fan pathSites⟩

end PeeledShortArmCover

end ImmersionAssembly.Multigraph
