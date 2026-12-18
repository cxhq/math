import IntegralFlowMenger
import LoopRoutes

namespace ImmersionAssembly.Multigraph

variable {V E A : Type*} {G : Multigraph V E}

private theorem EdgeWalk.end_mem_vertices {u v : V} (p : G.EdgeWalk u v) : v ∈ p.vertices := by
  induction p with
  | nil => exact List.mem_cons_self
  | cons _ _ _ ih => exact List.mem_cons_of_mem _ ih

/-- Identify vertices while retaining physical edge names. Edges collapsed
to loops have no effect on cuts or simple paths. -/
private def identify (G : Multigraph V E) (f : V → A) : Multigraph A E where
  ends e := (f (G.tail e), f (G.head e))

private theorem identify_joins {f : V → A} {e : E} {a b : A}
    (h : (G.identify f).Joins e a b) :
    ∃ x y, f x = a ∧ f y = b ∧ G.Joins e x y :=
  h.elim (fun h => ⟨G.tail e, G.head e, h.1, h.2, Or.inl ⟨rfl, rfl⟩⟩)
    (fun h => ⟨G.head e, G.tail e, h.2, h.1, Or.inr ⟨rfl, rfl⟩⟩)

/-- A simple path through singleton interior fibers lifts with exactly the
same edge list. Its first and last edges give the original endpoints. -/
private theorem lift_identified {f : V → A} {a b : A} (p : (G.identify f).EdgeWalk a b)
    (simple : p.vertices.Nodup) (different : a ≠ b)
    (interior : ∀ z ∈ p.vertices, z ≠ a → z ≠ b → ∀ x y, f x = z → f y = z → x = y) :
    ∃ x y, f x = a ∧ f y = b ∧ ∃ q : G.EdgeWalk x y, q.edges = p.edges := by
  induction p with
  | nil => exact (different rfl).elim
  | @cons a v b e joins p ih =>
    obtain ⟨x, y, hx, hy, edge⟩ := identify_joins joins
    by_cases h : v = b
    · have empty : p.edges = [] := by
        subst b
        cases p with
        | nil => rfl
        | cons f hf q =>
          have nodup := (List.nodup_cons.mp (List.nodup_cons.mp simple).2).1
          exact (nodup q.end_mem_vertices).elim
      exact ⟨x, y, hx, hy.trans h, .cons e edge (.nil _), by simp [empty]⟩
    · have hn := List.nodup_cons.mp simple
      have fibers (z : A) (hz : z ∈ p.vertices) (_ : z ≠ v) (hb : z ≠ b) :=
        interior z (List.mem_cons_of_mem _ hz) (fun ha => hn.1 (ha ▸ hz)) hb
      obtain ⟨u, w, hu, hw, q, eq⟩ := ih hn.2 h fibers
      have yu := interior v (List.mem_cons_of_mem _ p.start_mem_vertices)
        (fun ha => hn.1 (ha ▸ p.start_mem_vertices)) h y u hy hu
      subst u
      exact ⟨x, w, hx, hw, .cons e edge q, by simp [eq]⟩

/-- Edge Menger for two disjoint vertex sets. Consolidate each terminal set
and lift the simple paths at their first and last physical edges. -/
theorem edge_menger_sets [Finite V] [Fintype E] {S T : Set V} (separate : Disjoint T S) {k : ℕ}
    (lower : ∀ U : Set V, S ⊆ U → Disjoint T U → k ≤ (G.cut ∅ U).card) :
    ∃ (start finish : Fin k → V) (path : ∀ a, G.EdgeWalk (start a) (finish a)),
      (∀ a, start a ∈ S ∧ finish a ∈ T ∧ (path a).edges.Nodup) ∧
      Pairwise (fun a b => Disjoint {e | e ∈ (path a).edges} {e | e ∈ (path b).edges}) := by
  classical
  let f (v : V) : Bool ⊕ V := if v ∈ S then .inl false else if v ∈ T then .inl true else .inr v
  let H := G.identify f
  letI : Fintype V := Fintype.ofFinite _
  have start_iff (v : V) : f v = .inl false ↔ v ∈ S := by
    by_cases hs : v ∈ S
    · simp [f, hs]
    · by_cases ht : v ∈ T <;> simp [f, hs, ht]
  have finish_iff (v : V) : f v = .inl true ↔ v ∈ T := by
    by_cases ht : v ∈ T
    · simp [f, ht, fun hs => Set.disjoint_left.mp separate ht hs]
    · by_cases hs : v ∈ S <;> simp [f, hs, ht]
  have fibers (z : Bool ⊕ V) (hs : z ≠ .inl false) (ht : z ≠ .inl true) :
      ∀ x y, f x = z → f y = z → x = y := by
    intro x y hx hy
    have right (v : V) (h : f v = z) : Sum.inr v = z := by
      have ns : v ∉ S := fun hmem => hs (h.symm.trans ((start_iff v).mpr hmem))
      have nt : v ∉ T := fun hmem => ht (h.symm.trans ((finish_iff v).mpr hmem))
      simpa [f, ns, nt] using h
    exact Sum.inr.inj ((right x hx).trans (right y hy).symm)
  obtain ⟨edges, reached, disjoint⟩ := H.edge_menger
    (show Sum.inl false ≠ (Sum.inl true : Bool ⊕ V) by simp) (n := k) (by
      intro U hs ht
      have cut : H.cut ∅ U = G.cut ∅ (f ⁻¹' U) := by
        ext e
        simp [H, identify, tail, head]
      rw [cut]
      apply lower
      · intro v hv
        change f v ∈ U
        rwa [(start_iff v).mpr hv]
      · rw [Set.disjoint_left]
        intro v hv hv'
        change f v ∈ U at hv'
        rw [(finish_iff v).mpr hv] at hv'
        exact ht hv' )
  have paths (a : Fin k) : ∃ x y, x ∈ S ∧ y ∈ T ∧
      ∃ q : G.EdgeWalk x y, q.edges.Nodup ∧ ∀ e ∈ q.edges, e ∈ edges a := by
    obtain ⟨p, simple, nodup, used⟩ := EdgeWalk.exists_path (reached a)
    obtain ⟨x, y, hx, hy, q, eq⟩ := lift_identified p simple (by simp)
      (fun z _ => fibers z)
    exact ⟨x, y, (start_iff x).mp hx, (finish_iff y).mp hy, q, eq.symm ▸ nodup,
      fun e he => used e (eq ▸ he)⟩
  choose start finish hs ht path hn support using paths
  exact ⟨start, finish, path, fun a => ⟨hs a, ht a, hn a⟩,
    fun _ _ hab => Set.disjoint_left.mpr (fun _ he hf =>
      Set.disjoint_left.mp (disjoint hab) (support _ _ he) (support _ _ hf))⟩

end ImmersionAssembly.Multigraph
