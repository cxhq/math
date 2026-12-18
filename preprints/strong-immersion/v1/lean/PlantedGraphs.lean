import GroundedConsolidation
import NumberedConsolidation

namespace ImmersionAssembly.FiniteGraph

open Multigraph

/-- A planted graph has a marked degree-`k` root linked to its high vertices. -/
structure Planted (Q : Type*) (m t h k : ℕ) extends Decorated Q m where
  mem_class : carrier ∈ highClass t h k
  root : Fin carrier.vertices
  root_degree : carrier.degree root = k
  root_marked : ∃ es, decoration.order root = some es
  root_linked : ∀ v, h ≤ carrier.degree v → carrier.EdgeConnected k root v

namespace Planted

variable {Q : Type*} {m t h k : ℕ}

instance [Preorder Q] : Preorder (Planted Q m t h k) where
  le G H := ∃ f : OrderedImmersion G.decoration H.decoration, f.vertex G.root = H.root
  le_refl G := ⟨OrderedImmersion.refl G.decoration G.carrier.loopless, rfl⟩
  le_trans G H K := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨f.trans g H.carrier.loopless, (congrArg g.vertex hf).trans hg⟩

private noncomputable instance {G : FiniteGraph} {S : Set (Fin G.vertices)} :
    Fintype (G.graph.PlantEdge S) := G.graph.plantEdgeFintype S

/-- The numbered planted shore of a cut. Its only new vertex has degree
`k`, and all its cuts lift along the consolidation map. -/
noncomputable def ofCut {G : Decorated Q m} (hG : G.carrier ∈ highClass t h k)
    {S : Set (Fin G.carrier.vertices)} (order : G.carrier.graph.BoundaryOrder S k)
    (q : Q) (hm : k ≤ m) (hk : k < h)
    {r : Fin G.carrier.vertices} (hr : r ∉ S)
    (linked : ∀ v ∈ S, h ≤ G.carrier.degree v → G.carrier.EdgeConnected k r v)
    (immerses : (G.carrier.graph.planted S).StrongImmersion G.carrier.graph) :
    Planted Q m t h k := by
  let J := G.carrier.graph.planted S
  let loopless := G.carrier.graph.planted_loopless G.carrier.loopless S
  let numbered := J.numberedDecoration loopless (order.decoration G.decoration q)
    (order.decoration_bounded _ _ G.bound hm)
  let names := J.numberedRenaming loopless
  have cutSize : (G.carrier.graph.cut ∅ S).card = k := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using (Fintype.card_congr order).symm
  have deg (x : Option S) : numbered.carrier.degree (names.vertex x) =
      x.elim k (fun v => G.carrier.degree v.val) := by
    change (J.numberedGraph loopless).degree (names.vertex x) = _
    rw [degree_eq_card, names.degree_card]
    cases x with
    | none => exact (G.carrier.graph.planted_root_degree S).trans cutSize
    | some x => rw [G.carrier.graph.planted_shore_degree, ← degree_eq_card]; rfl
  have liftCut {x y : Option S}
      (link : G.carrier.EdgeConnected k (plantEmbedding hr x) (plantEmbedding hr y)) :
      numbered.carrier.EdgeConnected k (names.vertex x) (names.vertex y) := by
    intro T hx hy
    change k ≤ ((J.numberedGraph loopless).graph.cut ∅ T).card
    rw [names.cut_card, G.carrier.graph.planted_cut_card]
    have lift (z : Option S) : plantVertex S (plantEmbedding hr z) = z := by
      cases z with
      | none => exact Route.plant_none.mpr hr
      | some z => exact Route.plant_some.mpr rfl
    exact link (plantVertex S ⁻¹' (names.vertex ⁻¹' T))
      (by simpa only [Set.mem_preimage, lift] using hx)
      (by simpa only [Set.mem_preimage, lift] using hy)
  have low : numbered.carrier.degree (names.vertex none) = k := deg none
  have high (x : S) : numbered.carrier.degree (names.vertex (some x)) = G.carrier.degree x.val :=
    deg (some x)
  refine { toDecorated := numbered
           mem_class := ⟨numbered_connected loopless none (G.carrier.graph.planted_connected hr hG.1.2),
             numbered_exclusion hG.2.1 loopless immerses, ?_⟩
           root := names.vertex none
           root_degree := deg none
           root_marked := ⟨order.plantList.map names.edge, by
             change ((order.decoration G.decoration q).order (names.vertex.symm (names.vertex none))).map
               (List.map names.edge) = _
             rw [Equiv.symm_apply_apply]
             rfl⟩
           root_linked := ?_ }
  · intro x y hx hy
    obtain ⟨_ | x, rfl⟩ := names.vertex.surjective x
    · exact (not_le_of_gt hk (low ▸ hx)).elim
    · obtain ⟨_ | y, rfl⟩ := names.vertex.surjective y
      · exact (not_le_of_gt hk (low ▸ hy)).elim
      · exact liftCut (hG.2.2 x.val y.val (high x ▸ hx) (high y ▸ hy))
  · intro x hx
    obtain ⟨_ | x, rfl⟩ := names.vertex.surjective x
    · exact (not_le_of_gt hk (low ▸ hx)).elim
    · exact liftCut (linked x.val x.property (high x ▸ hx))

/-- The shores eligible to become children of a planted graph. -/
structure IsLimbSet (P : Planted Q m t h k) (S : Set (Fin P.carrier.vertices)) : Prop where
  high : ∃ g ∈ S, h ≤ P.carrier.degree g
  avoids_root : P.root ∉ S
  extra_outside : ∃ v, v ∉ S ∧ v ≠ P.root
  boundary : (P.carrier.graph.cut ∅ S).card = k

abbrev LimbSet (P : Planted Q m t h k) := {S // P.IsLimbSet S}

variable [Preorder Q]

/-- The transported order, comparison to the parent, and grounding
segments of a limb. Both sides retain the same physical crossing edges. -/
structure LimbData (P : Planted Q m t h k) (S : Set (Fin P.carrier.vertices)) (g : S) where
  order : P.carrier.graph.BoundaryOrder S k
  intoParent : OrderedImmersion (order.decoration P.decoration (P.decoration.label P.root)) P.decoration
  root : intoParent.vertex none = P.root
  fixed : ∀ x : S, intoParent.vertex (some x) = x.val
  segments : P.carrier.graph.ShoreLinkage S g
  numbered_paths : ∃ es, P.decoration.order P.root = some es ∧
    ∃ path : Fin k → P.carrier.graph.Route {P.root, g.val} P.root g.val,
      Pairwise (fun i j => Disjoint (path i).edges (path j).edges) ∧
      List.ofFn (fun i => (path i).first) = es ∧
      ∀ i, (order i).val ∈ (path i).edges ∧
        ∀ e ∈ (path i).edges, e ∈ P.carrier.graph.cut ∅ S → e = (order i).val

namespace LimbData

variable {P : Planted Q m t h k} {S : Set (Fin P.carrier.vertices)} {g : S}

noncomputable def child (data : P.LimbData S g) (hs : P.IsLimbSet S) (hm : k ≤ m) (hk : k < h) :
    Planted Q m t h k :=
  ofCut P.mem_class data.order (P.decoration.label P.root) hm hk hs.avoids_root
    (fun v _ hv => P.root_linked v hv) ⟨data.intoParent.toImmersion⟩

theorem child_smaller (data : P.LimbData S g) (hs : P.IsLimbSet S) (hm : k ≤ m) (hk : k < h) :
    (data.child hs hm hk).carrier.vertices < P.carrier.vertices := by
  classical
  obtain ⟨v, hv, hvr⟩ := hs.extra_outside
  have miss : v ∉ Set.range (plantEmbedding (S := S) hs.avoids_root) := by
    rw [plantEmbedding_range]
    exact fun h => (Set.mem_insert_iff.mp h).elim hvr hv
  have lt := Fintype.card_lt_of_injective_not_surjective (plantEmbedding (S := S) hs.avoids_root)
    (plantEmbedding (S := S) hs.avoids_root).injective (fun surj => miss (surj v))
  simpa only [child, ofCut, numberedDecoration, numberedGraph, Nat.card_eq_fintype_card,
    Fintype.card_fin] using lt

theorem child_le (data : P.LimbData S g) (hs : P.IsLimbSet S) (hm : k ≤ m) (hk : k < h) :
    data.child hs hm hk ≤ P := by
  let H := P.carrier.graph.planted S
  let hl := P.carrier.graph.planted_loopless P.carrier.loopless S
  let names := H.numberedRenaming hl
  refine ⟨(names.orderedSymm hl _).trans data.intoParent hl, ?_⟩
  change data.intoParent.vertex (names.vertex.symm (names.vertex none)) = P.root
  rw [Equiv.symm_apply_apply]
  exact data.root

end LimbData

/-- Lemma 4.2. The two segments at each boundary edge give the linkage
from the marked root to the chosen high vertex, its numbering, the
smaller rooted comparison and the grounding paths. -/
theorem limb (P : Planted Q m t h k) {S : Set (Fin P.carrier.vertices)} (hs : P.IsLimbSet S)
    (g : S) (hg : h ≤ P.carrier.degree g.val) (hm : k ≤ m) (hk : k < h) :
    ∃ data : P.LimbData S g,
      (data.child hs hm hk).carrier.vertices < P.carrier.vertices ∧ data.child hs hm hk ≤ P := by
  have link := P.root_linked g.val hg
  obtain ⟨inside⟩ := ShoreLinkage.exists_of_minimum g hs.avoids_root (fun T ht hr => by
    rw [hs.boundary]
    exact link.symm T ht hr)
  obtain ⟨outside⟩ := ShoreLinkage.exists_of_minimum (G := P.carrier.graph) (S := Sᶜ) ⟨P.root, hs.avoids_root⟩
    (show g.val ∉ Sᶜ from fun h => h g.property) (fun T ht hg => by
      rw [cut_compl, hs.boundary]
      exact link T ht hg)
  obtain ⟨es, hes⟩ := P.root_marked
  have len : es.length = k := (marked_length_eq_degree P.decoration hes).trans P.root_degree
  have size := hs.boundary.trans len.symm
  have make (n : ℕ) (hn : es.length = n) :
      ∃ (order : P.carrier.graph.BoundaryOrder S n)
        (f : OrderedImmersion (order.decoration P.decoration (P.decoration.label P.root)) P.decoration),
        f.vertex none = P.root ∧ (∀ x : S, f.vertex (some x) = x.val) ∧
        ∃ path : Fin n → P.carrier.graph.Route {P.root, g.val} P.root g.val,
          Pairwise (fun i j => Disjoint (path i).edges (path j).edges) ∧
          List.ofFn (fun i => (path i).first) = es ∧
          ∀ i, (order i).val ∈ (path i).edges ∧
            ∀ e ∈ (path i).edges, e ∈ P.carrier.graph.cut ∅ S → e = (order i).val := by
    subst n
    let order := outside.orderFromRoot hs.avoids_root es (P.decoration.valid _ _ hes) size
    obtain ⟨paths, disjoint, crosses, first⟩ := ShoreLinkage.joined_routes hs.avoids_root g inside outside
    refine ⟨order, outside.compareToParent P.carrier.loopless hs.avoids_root P.decoration es hes size,
      rfl, fun _ => rfl, fun i => paths (order i),
      fun i j ne => disjoint (order.injective.ne ne), ?_, fun i => crosses (order i)⟩
    refine (congrArg List.ofFn (funext fun i => (first (order i)).trans ?_)).trans (List.ofFn_get es)
    exact outside.orderFromRoot_first hs.avoids_root es (P.decoration.valid _ _ hes) size i
  obtain ⟨order, f, root, fixed, paths⟩ := make k len
  let data : P.LimbData S g := ⟨order, f, root, fixed, inside, es, hes, paths⟩
  exact ⟨data, data.child_smaller hs hm hk, data.child_le hs hm hk⟩

end Planted
end ImmersionAssembly.FiniteGraph
