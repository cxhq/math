import GraphParts
import LayoutWires
import LoopRoutes

namespace ImmersionAssembly.Multigraph

namespace EdgeWalk

variable {V E : Type*} {G : Multigraph V E} {u v x : V}

/-- Every visit to an internal vertex of a trail uses two different edges. -/
theorem exists_other_incident (p : G.EdgeWalk u v)
    (ht : p.edges.Nodup) {e : E} (he : e ∈ p.edges) (hx : G.Incident e x)
    (hu : x ≠ u) (hv : x ≠ v) :
    ∃ a ∈ p.edges, a ≠ e ∧ G.Incident a x := by
  induction p with
  | nil => simp at he
  | @cons u w v a ha q ih =>
    have hnodup := List.nodup_cons.mp ht
    rcases List.mem_cons.mp he with rfl | he'
    · have h := (ha.incident_iff.mp hx).resolve_left hu
      subst x
      have hq : q.edges ≠ [] := fun h => hv (q.ends_eq_of_no_edges h)
      have hm := q.first_mem hq
      exact ⟨q.first hq, List.mem_cons_of_mem _ hm, fun h => hnodup.1 (h ▸ hm),
        q.first_incident hq⟩
    · by_cases hw : x = w
      · subst x
        exact ⟨a, List.mem_cons_self, fun h => hnodup.1 (h.symm ▸ he'), ha.right⟩
      · obtain ⟨b, hb, hne, hi⟩ := ih hnodup.2 he' hw hv
        exact ⟨b, List.mem_cons_of_mem _ hb, hne, hi⟩

end EdgeWalk

namespace Layout.Parts

variable {V E W F : Type*} {n m : ℕ} (L : Parts V n) (G : Multigraph V E)

abbrev through (e : E) : Set (L.Segment G) := {s | s.2.val = e}

private theorem first_lt (e : E) (hl : G.tail e ≠ G.head e) : L.lo G e / 2 < n := by
  obtain ⟨i, hi⟩ := L.exists_band_of_ne G e hl
  have hh : L.lo G e < 2 * (i.val + 1) := hi.1
  have := i.isLt
  omega

private theorem hi_pos (e : E) (hl : G.tail e ≠ G.head e) : 0 < L.hi G e := by
  obtain ⟨i, hi⟩ := L.exists_band_of_ne G e hl
  have hh : 2 * i.val < L.hi G e := hi.2
  omega

private theorem last_lt (e : E) (hl : G.tail e ≠ G.head e) : (L.hi G e - 1) / 2 < n := by
  have hh : L.hi G e ≤ 2 * n := L.rank_le (L.upper G e)
  have := L.hi_pos G e hl
  omega

private def firstBand_of_ne (e : E) (hl : G.tail e ≠ G.head e) : Fin n := ⟨L.lo G e / 2, L.first_lt G e hl⟩

private def lastBand_of_ne (e : E) (hl : G.tail e ≠ G.head e) : Fin n := ⟨(L.hi G e - 1) / 2, L.last_lt G e hl⟩

private theorem occupies_iff_interval_of_ne (e : E) (hl : G.tail e ≠ G.head e) (i : Fin n) :
    L.occupies G i e ↔ (L.firstBand_of_ne G e hl).val ≤ i.val ∧ i.val ≤ (L.lastBand_of_ne G e hl).val := by
  have := L.hi_pos G e hl
  change (L.lo G e < 2 * (i.val + 1) ∧ 2 * i.val < L.hi G e) ↔
    L.lo G e / 2 ≤ i.val ∧ i.val ≤ (L.hi G e - 1) / 2
  omega

private theorem first_le_last (e : E) (hl : G.tail e ≠ G.head e) :
    (L.firstBand_of_ne G e hl).val ≤ (L.lastBand_of_ne G e hl).val := by
  obtain ⟨i, hi⟩ := L.exists_band_of_ne G e hl
  have h := (L.occupies_iff_interval_of_ne G e hl i).mp hi
  exact h.1.trans h.2

private abbrev segmentAt (e : E) (i : Fin n) (h : L.occupies G i e) : L.Segment G :=
  ⟨i, e, h⟩

private def firstSegment_of_ne (e : E) (hl : G.tail e ≠ G.head e) : L.Segment G :=
  L.segmentAt G e (L.firstBand_of_ne G e hl)
    ((L.occupies_iff_interval_of_ne G e hl _).mpr ⟨le_rfl, L.first_le_last G e hl⟩)

private def lastSegment_of_ne (e : E) (hl : G.tail e ≠ G.head e) : L.Segment G :=
  L.segmentAt G e (L.lastBand_of_ne G e hl)
    ((L.occupies_iff_interval_of_ne G e hl _).mpr ⟨L.first_le_last G e hl, le_rfl⟩)

private theorem firstSegment_tail_of_ne (e : E) (hl : G.tail e ≠ G.head e) :
    L.segmentTail G (L.firstSegment_of_ne G e hl) = .inl (L.lower G e) := by
  have hn : ¬ L.lo G e < 2 * (L.lo G e / 2) := by omega
  simp [segmentTail, firstSegment_of_ne, firstBand_of_ne, hn]

private theorem lastSegment_head_of_ne (e : E) (hl : G.tail e ≠ G.head e) :
    L.segmentHead G (L.lastSegment_of_ne G e hl) = .inl (L.upper G e) := by
  have hp := L.hi_pos G e hl
  have hn : ¬ 2 * ((L.hi G e - 1) / 2 + 1) < L.hi G e := by omega
  simp [segmentHead, lastSegment_of_ne, lastBand_of_ne, hn]

private theorem consecutive_wire (e : E) {i j : Fin n} (hi : L.occupies G i e)
    (hj : L.occupies G j e) (hij : i.val + 1 = j.val) :
    ∃ p : L.Wire G, L.segmentHead G (L.segmentAt G e i hi) = Sum.inr p ∧
      L.segmentTail G (L.segmentAt G e j hj) = Sum.inr p := by
  have h : rightSite i = leftSite j := Fin.ext hij
  have hLo : L.lo G e < 2 * j.val := by rw [← hij]; exact hi.1
  let p : L.Wire G := ⟨(e, leftSite j), hLo, hj.2⟩
  refine ⟨p, ?_, ?_⟩
  · exact (L.segmentHead_eq_wire_iff G _ _).mpr ⟨rfl, h⟩
  · exact (L.segmentTail_eq_wire_iff G _ _).mpr ⟨rfl, rfl⟩

private theorem segment_reaches (e : E) (i : Fin n) (h : L.occupies G i e) :
    (L.wiredGraph G).Reaches (L.through G e)
      (L.segmentTail G (L.segmentAt G e i h)) (L.segmentHead G (L.segmentAt G e i h)) :=
  Reaches.single (e := L.segmentAt G e i h) rfl (Or.inl ⟨rfl, rfl⟩)

private theorem consecutive_occupies (e : E) (hl : G.tail e ≠ G.head e) (k : ℕ)
    (hk : k + 1 < n) (hs : (L.firstBand_of_ne G e hl).val ≤ k)
    (h : L.occupies G ⟨k+1, hk⟩ e) : L.occupies G ⟨k, by omega⟩ e := by
  refine (L.occupies_iff_interval_of_ne G e hl _).mpr ⟨hs, ?_⟩
  have he := ((L.occupies_iff_interval_of_ne G e hl _).mp h).2
  change k + 1 ≤ _ at he
  change k ≤ _
  omega

private theorem through_reaches_of_ne (e : E) (hl : G.tail e ≠ G.head e) :
    (L.wiredGraph G).Reaches (L.through G e) (.inl (L.lower G e)) (.inl (L.upper G e)) := by
  have throughEnd (k : ℕ) (hs : (L.firstBand_of_ne G e hl).val ≤ k) :
      ∀ (hk : k < n) (h : L.occupies G ⟨k, hk⟩ e),
        (L.wiredGraph G).Reaches (L.through G e) (.inl (L.lower G e))
          (L.segmentHead G (L.segmentAt G e ⟨k, hk⟩ h)) := by
    induction k, hs using Nat.le_induction with
    | base =>
      intro hk h
      have step := L.segment_reaches G e (L.firstBand_of_ne G e hl) h
      have ht := L.firstSegment_tail_of_ne G e hl
      change L.segmentTail G (L.segmentAt G e (L.firstBand_of_ne G e hl) h) = _ at ht
      rw [ht] at step
      exact step
    | succ k hstart ih =>
      intro hk h
      have hprev := L.consecutive_occupies G e hl k hk hstart h
      have before := ih (by omega) hprev
      have step := L.segment_reaches G e ⟨k+1, hk⟩ h
      obtain ⟨p, hp, hp'⟩ := L.consecutive_wire G e hprev h rfl
      rw [hp] at before
      rw [hp'] at step
      exact before.trans step
  let s := L.lastSegment_of_ne G e hl
  have h := throughEnd s.1.val (L.first_le_last G e hl) s.1.isLt s.2.property
  change (L.wiredGraph G).Reaches (L.through G e) (.inl (L.lower G e)) (L.segmentHead G s) at h
  rw [L.lastSegment_head_of_ne G e hl] at h
  exact h

/-- Lift one edge with distinct endpoints through its subdivision. -/
theorem through_endpoints_of_ne (e : E) (hl : G.tail e ≠ G.head e) :
    (L.wiredGraph G).Reaches (L.through G e) (.inl (G.tail e)) (.inl (G.head e)) := by
  have reached := L.through_reaches_of_ne G e hl
  rcases L.oriented G e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂]
    exact reached
  · rw [h₁, h₂]
    exact reached.symm

def firstBand (hl : G.Loopless) (e : E) : Fin n := L.firstBand_of_ne G e (hl e)

def lastBand (hl : G.Loopless) (e : E) : Fin n := L.lastBand_of_ne G e (hl e)

theorem occupies_iff_interval (hl : G.Loopless) (e : E) (i : Fin n) :
    L.occupies G i e ↔ (L.firstBand G hl e).val ≤ i.val ∧ i.val ≤ (L.lastBand G hl e).val :=
  L.occupies_iff_interval_of_ne G e (hl e) i

def firstSegment (hl : G.Loopless) (e : E) : L.Segment G :=
  L.firstSegment_of_ne G e (hl e)

def lastSegment (hl : G.Loopless) (e : E) : L.Segment G :=
  L.lastSegment_of_ne G e (hl e)

@[simp] theorem firstSegment_tail (hl : G.Loopless) (e : E) :
    L.segmentTail G (L.firstSegment G hl e) = .inl (L.lower G e) :=
  L.firstSegment_tail_of_ne G e (hl e)

@[simp] theorem lastSegment_head (hl : G.Loopless) (e : E) :
    L.segmentHead G (L.lastSegment G hl e) = .inl (L.upper G e) :=
  L.lastSegment_head_of_ne G e (hl e)

/-- All occupied bands of one edge form a chain from its lower to its upper
original end, with only the edge's own segments used. -/
theorem through_reaches (hl : G.Loopless) (e : E) :
    (L.wiredGraph G).Reaches (L.through G e) (.inl (L.lower G e)) (.inl (L.upper G e)) :=
  L.through_reaches_of_ne G e (hl e)

theorem through_endpoints (hl : G.Loopless) (e : E) :
    (L.wiredGraph G).Reaches (L.through G e) (.inl (G.tail e)) (.inl (G.head e)) :=
  L.through_endpoints_of_ne G e (hl e)

theorem incident_original {s : L.Segment G} {x : V}
    (h : (L.wiredGraph G).Incident s (.inl x)) : G.Incident s.2.val x := by
  apply (L.oriented G s.2.val).incident_iff.mpr
  change L.segmentTail G s = .inl x ∨ L.segmentHead G s = .inl x at h
  rcases h with ha | hb
  · unfold segmentTail at ha
    split at ha
    · contradiction
    · exact Or.inl (Sum.inl.inj ha).symm
  · unfold segmentHead at hb
    split at hb
    · contradiction
    · exact Or.inr (Sum.inl.inj hb).symm

private noncomputable def subdivisionRoute (hl : G.Loopless) (e : E) :
    (L.wiredGraph G).TrailRoute (Set.range (Sum.inl : V → L.WiredVertex G))
      (.inl (G.tail e)) (.inl (G.head e)) := by
  let h := (EdgeWalk.exists_path (L.through_endpoints G hl e))
  refine ⟨h.choose, fun hn => hl e (Sum.inl.inj (h.choose.ends_eq_of_no_edges hn)), h.choose_spec.2.1, ?_⟩
  rintro s _ hs ⟨x, rfl⟩ hinc
  have he : s.2.val = e := h.choose_spec.2.2 s hs
  have hinc' : G.Incident e x := he ▸ L.incident_original G hinc
  rcases hinc' with h | h
  · exact Or.inl (congrArg Sum.inl h.symm)
  · exact Or.inr (congrArg Sum.inl h.symm)

private theorem subdivisionRoute_support (hl : G.Loopless) (e : E) {s : L.Segment G}
    (h : s ∈ (L.subdivisionRoute G hl e).walk.edges) : s.2.val = e :=
  (EdgeWalk.exists_path (L.through_endpoints G hl e)).choose_spec.2.2 s h

/-- Subdivision represents each original edge by its own edge-disjoint trail. -/
noncomputable def subdivision (hl : G.Loopless) : G.TrailImmersion (L.wiredGraph G) where
  vertex := Function.Embedding.inl
  route := L.subdivisionRoute G hl
  disjoint := by
    intro e g heg
    rw [Set.disjoint_left]
    intro s he hg
    exact heg ((L.subdivisionRoute_support G hl e he).symm.trans (L.subdivisionRoute_support G hl g hg))

theorem subdivision_endEdge_name (hl : G.Loopless) (e : E) (x : V) :
    (((L.subdivision G hl).toImmersion hl).endEdge e x).2.val = e := by
  let f := (L.subdivision G hl).toImmersion hl
  have mem : f.endEdge e x ∈ (f.route e).edges := by
    unfold Immersion.endEdge
    split
    · exact (f.route e).first_mem
    · exact (f.route e).last_mem
  have trail := ((L.subdivision G hl).route e).toRoute_subset _ _ mem
  exact L.subdivisionRoute_support G hl e trail

private theorem transfer_wire {u v : V} (p : (L.wiredGraph G).EdgeWalk (.inl u) (.inl v))
    (ht : p.edges.Nodup) {s t : L.Segment G} {w : L.Wire G}
    (hs : (L.wiredGraph G).Incident s (.inr w)) (ht' : (L.wiredGraph G).Incident t (.inr w))
    (hne : s ≠ t) (hmem : s ∈ p.edges) : t ∈ p.edges := by
  obtain ⟨c, hc, hcs, hi⟩ := p.exists_other_incident ht hmem hs (by simp) (by simp)
  obtain ⟨a, b, _, _, hboth⟩ := L.wire_ports G w
  have he : c = t := by
    rcases (hboth s).mp hs with rfl | rfl <;>
      rcases (hboth t).mp ht' with rfl | rfl <;>
      rcases (hboth c).mp hi with rfl | rfl <;> aesop
  exact he ▸ hc

private theorem consecutive_used_iff (e : E) {i j : Fin n} (hi : L.occupies G i e)
    (hj : L.occupies G j e) (hij : i.val + 1 = j.val) {u v : V}
    (p : (L.wiredGraph G).EdgeWalk (.inl u) (.inl v)) (ht : p.edges.Nodup) :
    L.segmentAt G e i hi ∈ p.edges ↔ L.segmentAt G e j hj ∈ p.edges := by
  obtain ⟨w, hw₁, hw₂⟩ := L.consecutive_wire G e hi hj hij
  have hne : L.segmentAt G e i hi ≠ L.segmentAt G e j hj := by
    intro h
    have h' := congrArg (fun s : L.Segment G => s.1.val) h
    change i.val = j.val at h'
    omega
  exact ⟨L.transfer_wire G p ht (Or.inr hw₁) (Or.inl hw₂) hne,
    L.transfer_wire G p ht (Or.inl hw₂) (Or.inr hw₁) hne.symm⟩

private theorem segment_used_iff (hl : G.Loopless) {u v : V}
    (p : (L.wiredGraph G).EdgeWalk (.inl u) (.inl v)) (ht : p.edges.Nodup) (s : L.Segment G) :
    s ∈ p.edges ↔ L.firstSegment G hl s.2.val ∈ p.edges := by
  let e := s.2.val
  have along (k : ℕ) (hs : (L.firstBand G hl e).val ≤ k) :
      ∀ (hk : k < n) (h : L.occupies G ⟨k, hk⟩ e),
        L.segmentAt G e ⟨k, hk⟩ h ∈ p.edges ↔ L.firstSegment G hl e ∈ p.edges := by
    induction k, hs using Nat.le_induction with
    | base => exact fun _ _ => Iff.rfl
    | succ k hs ih =>
      intro hk h
      have hprev := L.consecutive_occupies G e (hl e) k hk hs h
      exact (L.consecutive_used_iff G e hprev h rfl p ht).symm.trans (ih (by omega) hprev)
  exact along s.1.val ((L.occupies_iff_interval G hl e s.1).mp s.2.property).1 s.1.isLt s.2.property

/-- A trail whose ends are original vertices traverses any subdivided edge
that it uses in full. -/
theorem segment_used_iff_same_edge (hl : G.Loopless) {u v : V}
    (p : (L.wiredGraph G).EdgeWalk (.inl u) (.inl v)) (ht : p.edges.Nodup)
    {s t : L.Segment G} (h : s.2.val = t.2.val) :
    s ∈ p.edges ↔ t ∈ p.edges := by
  rw [L.segment_used_iff G hl p ht s, L.segment_used_iff G hl p ht t, h]

private def project : L.WiredVertex G → V
  | .inl x => x
  | .inr w => L.lower G w.val.1

private theorem project_step (s : L.Segment G) {S : Set E} (hs : s.2.val ∈ S) :
    G.Reaches S (L.project G (L.segmentTail G s)) (L.project G (L.segmentHead G s)) := by
  unfold segmentTail segmentHead
  split <;> split
  · exact Reaches.refl
  · exact Reaches.single hs (L.oriented G s.2.val)
  · exact Reaches.refl
  · exact Reaches.single hs (L.oriented G s.2.val)

def usedOriginal (hl : G.Loopless) {u v : V}
    (p : (L.wiredGraph G).EdgeWalk (.inl u) (.inl v)) : Set E :=
  {e | L.firstSegment G hl e ∈ p.edges}

theorem projected_reaches (hl : G.Loopless) {u v : V}
    (p : (L.wiredGraph G).EdgeWalk (.inl u) (.inl v)) (h : p.edges.Nodup) :
    G.Reaches (L.usedOriginal G hl p) u v := by
  apply (p.reaches (S := {s | s ∈ p.edges}) fun _ hs => hs).substitute (L.project G)
  intro s hs
  exact L.project_step G s ((L.segment_used_iff G hl p h s).mp hs)

private theorem project_incidence (hl : G.Loopless) {u v x : V}
    (p : (L.wiredGraph G).EdgeWalk (.inl u) (.inl v)) (ht : p.edges.Nodup) {e : E}
    (hmem : e ∈ L.usedOriginal G hl p) (hinc : G.Incident e x) :
    ∃ s ∈ p.edges, s.2.val = e ∧ (L.wiredGraph G).Incident s (.inl x) := by
  rcases (L.oriented G e).incident_iff.mp hinc with h | h
  · refine ⟨L.firstSegment G hl e, hmem, rfl, Or.inl ?_⟩
    exact (L.firstSegment_tail G hl e).trans (congrArg Sum.inl h.symm)
  · have hm : L.lastSegment G hl e ∈ p.edges :=
      (L.segment_used_iff_same_edge G hl p ht
        (s := L.firstSegment G hl e) (t := L.lastSegment G hl e) rfl).mp hmem
    refine ⟨L.lastSegment G hl e, hm, rfl, Or.inr ?_⟩
    exact (L.lastSegment_head G hl e).trans (congrArg Sum.inl h.symm)

/-- Suppression retains the physical original edge used for each prescribed
first and last segment of the given route. -/
noncomputable def suppressRoute (hl : G.Loopless) {B : Set V} {u v : V}
    (hu : u ∈ B) (hv : v ∈ B)
    (r : (L.wiredGraph G).Route (Sum.inl '' B) (.inl u) (.inl v)) : G.Route B u v := by
  let t := r.toTrailRoute
  let p := t.walk
  have keepFirst : r.first ∈ p.edges := by
    have h := r.at_first ⟨u, hu, rfl⟩ (r.toTrailRoute_subset _ (p.first_mem t.nonempty))
      (p.first_incident t.nonempty)
    exact h ▸ p.first_mem t.nonempty
  have keepLast : r.last ∈ p.edges := by
    have hn : p.reverse.edges ≠ [] := by simpa using t.nonempty
    have hem : p.reverse.first hn ∈ p.edges := by simpa using p.reverse.first_mem hn
    have h := r.at_last ⟨v, hv, rfl⟩ (r.toTrailRoute_subset _ hem) (p.reverse.first_incident hn)
    exact h ▸ hem
  refine
    { distinct := fun he => r.distinct (congrArg Sum.inl he)
      edges := L.usedOriginal G hl p
      first := r.first.2.val
      last := r.last.2.val
      first_mem := (L.segment_used_iff G hl p t.trail r.first).mp keepFirst
      last_mem := (L.segment_used_iff G hl p t.trail r.last).mp keepLast
      first_inc := L.incident_original G r.first_inc
      last_inc := L.incident_original G r.last_inc
      reaches := L.projected_reaches G hl p t.trail
      contacts := ?_ }
  intro e x he hx hi
  obtain ⟨s, hs, hse, hsi⟩ := L.project_incidence G hl p t.trail he hi
  rcases r.contacts (r.toTrailRoute_subset s hs) ⟨x, hx, rfl⟩ hsi with h | h
  · exact Or.inl ⟨Sum.inl.inj h.1, hse.symm.trans (congrArg (fun s : L.Segment G => s.2.val) h.2)⟩
  · exact Or.inr ⟨Sum.inl.inj h.1, hse.symm.trans (congrArg (fun s : L.Segment G => s.2.val) h.2)⟩

@[simp] theorem suppressRoute_first (hl : G.Loopless) {B : Set V} {u v : V}
    (hu : u ∈ B) (hv : v ∈ B)
    (r : (L.wiredGraph G).Route (Sum.inl '' B) (.inl u) (.inl v)) :
    (L.suppressRoute G hl hu hv r).first = r.first.2.val := rfl

@[simp] theorem suppressRoute_last (hl : G.Loopless) {B : Set V} {u v : V}
    (hu : u ∈ B) (hv : v ∈ B)
    (r : (L.wiredGraph G).Route (Sum.inl '' B) (.inl u) (.inl v)) :
    (L.suppressRoute G hl hu hv r).last = r.last.2.val := rfl

theorem suppressRoute_support (hl : G.Loopless) {B : Set V} {u v : V}
    (hu : u ∈ B) (hv : v ∈ B)
    (r : (L.wiredGraph G).Route (Sum.inl '' B) (.inl u) (.inl v)) {e : E}
    (he : e ∈ (L.suppressRoute G hl hu hv r).edges) :
    L.firstSegment G hl e ∈ r.edges :=
  r.toTrailRoute_subset _ he

variable {H : Multigraph W F}

/-- Suppress the degree-two wires in the target of an immersion all of whose
branch images are original vertices. -/
noncomputable def suppressTarget (hl : G.Loopless) (f : H.Immersion (L.wiredGraph G))
    (φ : W ↪ V) (hφ : ∀ x, f.vertex x = .inl (φ x)) : H.Immersion G := by
  let route (e : F) : (L.wiredGraph G).Route (Sum.inl '' Set.range φ)
      (.inl (φ (H.tail e))) (.inl (φ (H.head e))) := by
    let r := (f.route e).copy (hφ _) (hφ _)
    refine { r with contacts := ?_ }
    intro s x hs hx hi
    have hx' : x ∈ Set.range f.vertex := by
      obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hx
      exact ⟨a, hφ a⟩
    exact r.contacts hs hx' hi
  refine ⟨φ, fun e => L.suppressRoute G hl ⟨_, rfl⟩ ⟨_, rfl⟩ (route e), ?_⟩
  intro e g heg
  rw [Set.disjoint_left]
  intro a hae hag
  have he := L.suppressRoute_support G hl (B := Set.range φ) ⟨_, rfl⟩ ⟨_, rfl⟩ (route e) hae
  have hg := L.suppressRoute_support G hl (B := Set.range φ) ⟨_, rfl⟩ ⟨_, rfl⟩ (route g) hag
  have het : L.firstSegment G hl a ∈ (f.route e).edges := by
    simpa only [route, Route.copy_edges] using he
  have hgt : L.firstSegment G hl a ∈ (f.route g).edges := by
    simpa only [route, Route.copy_edges] using hg
  exact Set.disjoint_left.mp (f.disjoint heg) het hgt

/-- Subdivision reflects strong immersion when the original vertices map to
original vertices. Suppression keeps the original edge names of the chosen
endpoint segments. -/
theorem wired_reflects {M : Parts W m} (hl : G.Loopless) (hh : H.Loopless)
    (f : (L.wiredGraph G).Immersion (M.wiredGraph H)) (orig : ∀ x : V, ∃ y : W, f.vertex (.inl x) = .inl y) :
    G.StrongImmersion H := by
  let g := ((L.subdivision G hl).toImmersion hl).trans f (L.wired_loopless G hl)
  let φ : V ↪ W := ⟨fun x => (orig x).choose, by
    intro x y he
    have hf := (orig x).choose_spec.trans ((congrArg Sum.inl he).trans (orig y).choose_spec.symm)
    exact Sum.inl.inj (f.vertex.injective hf)⟩
  exact ⟨M.suppressTarget H hh g φ (fun x => (orig x).choose_spec)⟩

end Layout.Parts
end ImmersionAssembly.Multigraph
