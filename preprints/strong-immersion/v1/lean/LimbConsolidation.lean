import OrderedConsolidation
import ConsolidationSplit

namespace ImmersionAssembly.Multigraph

variable {V E I Q R : Type*} {G : Multigraph V E} [Fintype E] {k : ℕ}

/-- An ordering of the boundary, in its physical edge identities. -/
abbrev BoundaryOrder (G : Multigraph V E) (S : Set V) (k : ℕ) :=
  Fin k ≃ (G.cut ∅ S : Finset E)

theorem mem_boundary {S : Set V} {e : E} :
    e ∈ G.cut ∅ S ↔ ¬ (G.tail e ∈ S ↔ G.head e ∈ S) := by
  simp [mem_cut]

namespace BoundaryOrder

variable {S : Set V} (order : G.BoundaryOrder S k)

/-- The boundary edges are the incidences at the planted root. -/
def plantAlias (G : Multigraph V E) (S : Set V) :
    (G.cut ∅ S : Finset E) ≃ {e : G.PlantEdge S // (G.planted S).Incident e none} where
  toFun e := by
    have hc := mem_boundary.mp e.property
    exact ⟨⟨e.val, by tauto⟩, Route.incident_none.mpr (by change G.tail e.val ∉ S ∨ G.head e.val ∉ S; tauto)⟩
  invFun e := by
    have hs := e.val.property
    have hr := Route.incident_none.mp e.property
    exact ⟨e.val.val, mem_boundary.mpr (by tauto)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The order on the complementary shore uses the same physical edges. -/
def complement (order : G.BoundaryOrder S k) : G.BoundaryOrder Sᶜ k :=
  order.trans (Equiv.subtypeEquivRight (fun e => by rw [cut_compl]))

/-- Use the same numbering after identifying equal shores. -/
def reindex {T : Set V} (eq : S = T) : G.BoundaryOrder T k := eq ▸ order

@[simp] theorem reindex_val {T : Set V} (eq : S = T) (i : Fin k) :
    (order.reindex eq i).val = (order i).val := by
  subst T
  rfl

def plantList : List (G.PlantEdge S) :=
  List.ofFn fun i => (plantAlias G S (order i)).val

theorem plantList_valid :
    order.plantList.Nodup ∧ ∀ e, e ∈ order.plantList ↔ (G.planted S).Incident e none := by
  refine ⟨List.nodup_ofFn.mpr (Subtype.val_injective.comp
    ((plantAlias G S).injective.comp order.injective)), fun e => ?_⟩
  rw [plantList, List.mem_ofFn]
  exact ⟨fun ⟨i, hi⟩ => hi ▸ (plantAlias G S (order i)).property,
    fun he => ⟨(order.trans (plantAlias G S)).symm ⟨e, he⟩,
      congrArg Subtype.val ((order.trans (plantAlias G S)).apply_symm_apply ⟨e, he⟩)⟩⟩

noncomputable def decoration (d : G.Decoration Q) (label : Q) : (G.planted S).Decoration Q :=
  d.plantWithOrder S label order.plantList order.plantList_valid

theorem decoration_bounded (d : G.Decoration Q) (label : Q) {m : ℕ}
    (bound : d.BoundedMarks m) (hm : k ≤ m) : (order.decoration d label).BoundedMarks m :=
  d.plantWithOrder_bounded S label _ order.plantList_valid bound (by
    simpa [plantList] using hm)

theorem decoration_order (d : G.Decoration Q) (label : Q) (x : S) :
    ((order.decoration d label).order (some x)).map (List.map Subtype.val) = d.order x.val :=
  d.planted_order_physical S (fun z => z.elim label (fun v => d.label v.val)) x

end BoundaryOrder

/-- A family of disjoint numbered shores. Its indices are the new ports. -/
structure CutFamily (G : Multigraph V E) [Fintype E] (I : Type*) (k : ℕ) where
  shore : I → Set V
  disjoint : Pairwise fun i j => Disjoint (shore i) (shore j)
  order : ∀ i, G.BoundaryOrder (shore i) k

namespace CutFamily

variable (A : G.CutFamily I k)

def Outside := {v : V // ∀ i, v ∉ A.shore i}

instance [Finite V] : Finite A.Outside :=
  Finite.of_injective (fun x : A.Outside => x.val) Subtype.val_injective

abbrev Vertex := A.Outside ⊕ I

noncomputable def project (v : V) : A.Vertex := by
  classical
  exact if h : ∃ i, v ∈ A.shore i then .inr h.choose
    else .inl ⟨v, fun i hi => h ⟨i, hi⟩⟩

theorem project_port {v : V} {i : I} : A.project v = .inr i ↔ v ∈ A.shore i := by
  classical
  unfold project
  split
  · rename_i h
    exact ⟨fun eq => (Sum.inr.inj eq) ▸ h.choose_spec, fun hv => congrArg Sum.inr
      (by_contra fun ne => Set.disjoint_left.mp (A.disjoint ne) h.choose_spec hv)⟩
  · rename_i h
    exact ⟨fun eq => (Sum.inl_ne_inr eq).elim, fun hv => (h ⟨i, hv⟩).elim⟩

@[simp] theorem project_outside {v : V} {x : A.Outside} : A.project v = .inl x ↔ v = x.val := by
  classical
  unfold project
  split
  · rename_i h
    exact ⟨fun eq => (Sum.inr_ne_inl eq).elim, fun eq => (x.property h.choose (show x.val ∈ A.shore h.choose by rw [← eq]; exact h.choose_spec)).elim⟩
  · exact ⟨fun eq => congrArg Subtype.val (Sum.inl.inj eq),
      fun eq => congrArg Sum.inl (Subtype.ext eq)⟩

noncomputable abbrev graph := G.torso A.project

theorem port_incident (i : I) (e : G.TorsoEdge A.project) :
    A.graph.Incident e (.inr i) ↔ e.val ∈ G.cut ∅ (A.shore i) := by
  simp only [mem_boundary]
  change (A.project (G.tail e.val) = .inr i ∨ A.project (G.head e.val) = .inr i) ↔ _
  rw [A.project_port, A.project_port]
  have noBoth : ¬ (G.tail e.val ∈ A.shore i ∧ G.head e.val ∈ A.shore i) :=
    fun h => e.property ((A.project_port.mpr h.1).trans (A.project_port.mpr h.2).symm)
  tauto

def portAlias (i : I) :
    (G.cut ∅ (A.shore i) : Finset E) ≃ {e : G.TorsoEdge A.project // A.graph.Incident e (.inr i)} where
  toFun e := by
    have hc := mem_boundary.mp e.property
    have cross : A.project (G.tail e.val) ≠ A.project (G.head e.val) := by
      intro eq
      apply hc
      rw [← A.project_port, ← A.project_port, eq]
    exact ⟨⟨e.val, cross⟩, (A.port_incident i _).mpr e.property⟩
  invFun e := ⟨e.val.val, (A.port_incident i _).mp e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def portList (i : I) : List (G.TorsoEdge A.project) :=
  List.ofFn fun j => (A.portAlias i (A.order i j)).val

theorem portList_valid (i : I) :
    (A.portList i).Nodup ∧ ∀ e, e ∈ A.portList i ↔ A.graph.Incident e (.inr i) := by
  refine ⟨List.nodup_ofFn.mpr (Subtype.val_injective.comp
    ((A.portAlias i).injective.comp (A.order i).injective)), fun e => ?_⟩
  rw [portList, List.mem_ofFn]
  exact ⟨fun ⟨j, hj⟩ => hj ▸ (A.portAlias i (A.order i j)).property,
    fun he => ⟨((A.order i).trans (A.portAlias i)).symm ⟨e, he⟩,
      congrArg Subtype.val (((A.order i).trans (A.portAlias i)).apply_symm_apply ⟨e, he⟩)⟩⟩

theorem outside_incident (x : A.Outside) (e : G.TorsoEdge A.project) :
    A.graph.Incident e (.inl x) ↔ G.Incident e.val x.val := by
  change (A.project (G.tail e.val) = .inl x ∨ A.project (G.head e.val) = .inl x) ↔ _
  simp [Incident]

theorem outside_crosses (hG : G.Loopless) (x : A.Outside) {e : E} (he : G.Incident e x.val) :
    A.project (G.tail e) ≠ A.project (G.head e) := by
  rintro eq
  rcases he with ht | hh
  · exact hG e (ht.trans (A.project_outside.mp (eq.symm.trans (A.project_outside.mpr ht))).symm)
  · exact hG e ((A.project_outside.mp (eq.trans (A.project_outside.mpr hh))).trans hh.symm)

noncomputable def decoration (d : G.Decoration Q) (label : A.Vertex → R) :
    A.graph.Decoration R where
  label := label
  order
    | .inl x => (d.order x.val).map (restrictIncidences ⟨Subtype.val, Subtype.val_injective⟩)
    | .inr i => some (A.portList i)
  valid
    | .inl x, es, he => by
        cases h : d.order x.val with
        | none => simp [h] at he
        | some old =>
          simp only [h, Option.map_some, Option.some.injEq] at he
          subst es
          obtain ⟨hn, hm⟩ := d.valid _ _ h
          exact ⟨restrictIncidences_nodup _ hn,
            fun e => (mem_restrictIncidences _ old e).trans ((hm _).trans (A.outside_incident x e).symm)⟩
    | .inr i, _, he => (Option.some.inj he) ▸ A.portList_valid i

theorem decoration_bounded (d : G.Decoration Q) (label : A.Vertex → R) {m : ℕ}
    (bound : d.BoundedMarks m) (hm : k ≤ m) : (A.decoration d label).BoundedMarks m := by
  intro x es he
  cases x with
  | inl x =>
    cases h : d.order x.val with
    | none => simp [decoration, h] at he
    | some old =>
      simp only [decoration, h, Option.map_some, Option.some.injEq] at he
      rw [← he]
      exact (restrictIncidences_length _ old).trans (bound _ _ h)
  | inr i =>
    have eq : A.portList i = es := Option.some.inj he
    rw [← eq, portList, List.length_ofFn]
    exact hm

theorem outside_order (hG : G.Loopless) (d : G.Decoration Q) (label : A.Vertex → R) (x : A.Outside) :
    ((A.decoration d label).order (.inl x)).map (List.map Subtype.val) = d.order x.val := by
  classical
  let names : G.TorsoEdge A.project ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
  change ((d.order x.val).map (restrictIncidences names)).map (List.map names) = d.order x.val
  cases h : d.order x.val with
  | none => rfl
  | some es =>
    rw [Option.map_some, Option.map_some, restrictIncidences_project]
    congr 1
    apply List.filter_eq_self.mpr
    intro e he
    exact decide_eq_true (show e ∈ Set.range names from
      ⟨⟨e, A.outside_crosses hG x ((d.valid _ _ h).2 e |>.mp he)⟩, rfl⟩)

theorem port_order (i : I) :
    (A.portList i).map Subtype.val = ((A.order i).plantList).map Subtype.val := by
  simp only [portList, BoundaryOrder.plantList, List.map_ofFn]
  rfl

theorem fiber_eq (i : I) : {v | A.project v = .inr i} = A.shore i :=
  Set.ext (fun _ => A.project_port)

/-- Convert a numbered boundary to the order on a projection fiber. -/
def fiberOrder (i : I) : G.BoundaryOrder {v | A.project v = .inr i} k :=
  (A.order i).reindex (A.fiber_eq i).symm

theorem fiber_order (i : I) :
    (A.portList i).map Subtype.val = ((A.fiberOrder i).plantList).map Subtype.val := by
  simp only [portList, BoundaryOrder.plantList, List.map_ofFn]
  congr 1
  funext j
  exact ((A.order i).reindex_val (A.fiber_eq i).symm j).symm

end CutFamily
end ImmersionAssembly.Multigraph
