import Multigraph

namespace ImmersionAssembly.Multigraph

open scoped Sym2

variable {V E : Type*} {G : Multigraph V E}

/-- The underlying simple graph of a set of edges. A path in it can be
lifted to the original graph by choosing a physical edge for each step. -/
def supportGraph (G : Multigraph V E) (S : Set E) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e ∈ S, G.Joins e u v
  symm := ⟨fun _ _ ⟨hne, e, he, hj⟩ => ⟨hne.symm, e, he, hj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

namespace Reaches

theorem reachable {S : Set E} {u v : V} (h : G.Reaches S u v) :
    (G.supportGraph S).Reachable u v := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y _ step ih =>
    by_cases h : x = y
    · simpa only [← h] using ih
    · exact ih.tail ⟨h, step⟩

end Reaches

namespace Route

variable {B : Set V} {u v : V}

/-- Extract a simple path from a route certificate, retaining its physical first
and last edges. The chosen underlying multigraph edges are pairwise distinct. -/
theorem exists_path (r : G.Route B u v) (hu : u ∈ B) (hv : v ∈ B) :
    ∃ (p : (G.supportGraph r.edges).Walk u v)
      (hp : ¬ p.Nil) (edgeOf : (G.supportGraph r.edges).Dart → E),
      p.IsPath ∧ (p.darts.map edgeOf).Nodup ∧
      (∀ d, edgeOf d ∈ r.edges ∧ G.Joins (edgeOf d) d.fst d.snd) ∧
      edgeOf (p.firstDart hp) = r.first ∧ edgeOf (p.lastDart hp) = r.last ∧
      ∀ x ∈ p.support, x ∈ B → x = u ∨ x = v := by
  classical
  obtain ⟨walk⟩ := r.reaches.reachable
  let p := walk.bypass
  have hp : ¬ p.Nil := fun hp => r.distinct hp.eq
  choose edgeOf he hj using (fun d : (G.supportGraph r.edges).Dart => d.adj.2)
  have project (d : (G.supportGraph r.edges).Dart) :
      s(G.tail (edgeOf d), G.head (edgeOf d)) = d.edge := by
    rcases hj d with h | h
    · show s(G.tail (edgeOf d), G.head (edgeOf d)) = s(d.fst, d.snd)
      rw [h.1, h.2]
    · show s(G.tail (edgeOf d), G.head (edgeOf d)) = s(d.fst, d.snd)
      rw [h.1, h.2, Sym2.eq_swap]
  have simple : p.IsPath := walk.bypass_isPath
  have edgeNodup : (p.darts.map edgeOf).Nodup := by
    have mapped : (p.darts.map edgeOf).map (fun e => s(G.tail e, G.head e)) = p.edges := by
      exact List.map_map.trans (List.map_congr_left (fun d _ => project d))
    exact List.Nodup.of_map _ (mapped.symm ▸ simple.isTrail.edges_nodup)
  have first : edgeOf (p.firstDart hp) = r.first :=
    r.at_first hu (he _) (by simpa using (hj (p.firstDart hp)).left)
  have last : edgeOf (p.lastDart hp) = r.last :=
    r.at_last hv (he _) (by simpa using (hj (p.lastDart hp)).right)
  refine ⟨p, hp, edgeOf, simple, edgeNodup, fun d => ⟨he d, hj d⟩, first, last, ?_⟩
  intro x hx hxb
  obtain ⟨k, hk, hkin⟩ := (SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil hp).mp hx
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hk
  have hd : G.Incident (edgeOf d) x := (hj d).incident_iff.mpr (Sym2.mem_iff.mp hkin)
  exact (r.contacts (he d) hxb hd).imp And.left And.left

end Route
end ImmersionAssembly.Multigraph
