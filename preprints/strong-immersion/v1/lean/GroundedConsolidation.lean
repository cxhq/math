import LimbLinkage

namespace ImmersionAssembly.Multigraph

variable {V E A : Type*} {G : Multigraph V E} {π : V → A}

theorem Reaches.consolidate {x y : V} (path : G.Reaches Set.univ x y) :
    (G.torso π).Reaches Set.univ (π x) (π y) := by
  classical
  apply path.substitute π
  intro e _
  by_cases h : π (G.tail e) = π (G.head e)
  · rw [h]
    exact Reaches.refl
  · exact Reaches.single (Set.mem_univ (⟨e, h⟩ : G.TorsoEdge π)) (Or.inl ⟨rfl, rfl⟩)

namespace TorsoGrounding

variable (ground : ∀ b, G.TorsoGrounding π b)

private def centers : A ↪ V :=
  ⟨fun b => (ground b).center, fun b c eq =>
    (ground b).center_mem.symm.trans ((congrArg π eq).trans (ground c).center_mem)⟩

private noncomputable def arm (b : A) (e : G.TorsoEdge π) : Set E := by
  classical
  exact if he : (G.torso π).Incident e b then (ground b).edges e he else ∅

private def reserved (e : G.TorsoEdge π) : Set E :=
  {e.val} ∪ ⋃ b, arm ground b e

private theorem arm_inside {b : A} {e : G.TorsoEdge π} {a : E} (ha : a ∈ arm ground b e) :
    (G.torso π).Incident e b ∧ π (G.tail a) = b ∧ π (G.head a) = b := by
  classical
  by_cases he : (G.torso π).Incident e b
  · rw [arm, dif_pos he] at ha
    exact ⟨he, (ground b).inside e he ha⟩
  · rw [arm, dif_neg he] at ha
    exact ha.elim

private theorem reserved_disjoint :
    Pairwise (fun e f => Disjoint (reserved ground e) (reserved ground f)) := by
  classical
  apply stitch_reservations_disjoint
    {a | π (G.tail a) ≠ π (G.head a)} (fun b => {a | π (G.tail a) = b ∧ π (G.head a) = b})
  · intro e a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact e.property
  · exact fun _ _ _ ha => (arm_inside ground ha).2
  · exact fun _ _ ne => Set.disjoint_singleton.mpr (fun he => ne (Subtype.ext he))
  · intro b e f ne
    by_cases he : (G.torso π).Incident e b <;> by_cases hf : (G.torso π).Incident f b
    · simpa only [arm, dif_pos he, dif_pos hf] using (ground b).disjoint e f he hf ne
    · simp [arm, hf]
    · simp [arm, he]
    · simp [arm, he]
  · exact fun _ => Set.disjoint_left.mpr (fun _ hx hy => hx (hy.1.trans hy.2.symm))
  · exact fun _ _ ne => Set.disjoint_left.mpr (fun _ hx hy => ne (hx.1.symm.trans hy.1))

/-- If all consolidated shores are grounded, the torso strongly immerses
in the original graph, taking each port to its grounding vertex. -/
noncomputable def torsoImmersion : (G.torso π).Immersion G := by
  classical
  have routes (e : G.TorsoEdge π) :
      ∃ p : G.Route (Set.range (centers ground))
        (centers ground ((G.torso π).tail e)) (centers ground ((G.torso π).head e)),
        p.edges ⊆ reserved ground e := by
    have inArm (z : V) (hz : G.Incident e.val z) :
        G.Reaches (reserved ground e) (centers ground (π z)) z := by
      have he : (G.torso π).Incident e (π z) :=
        hz.imp (congrArg π) (congrArg π)
      apply ((ground (π z)).reaches e he z rfl hz).mono
      intro a ha
      exact Or.inr (Set.mem_iUnion.mpr ⟨π z, by simpa only [arm, dif_pos he] using ha⟩)
    have crossing : G.Reaches (reserved ground e) (G.tail e.val) (G.head e.val) :=
      Reaches.single (e := e.val) (Or.inl (Set.mem_singleton e.val)) (Or.inl ⟨rfl, rfl⟩)
    have joined : G.Reaches (reserved ground e) (centers ground (π (G.tail e.val)))
        (centers ground (π (G.head e.val))) :=
      (inArm _ (Or.inl rfl)).trans
        (crossing.trans (inArm _ (Or.inr rfl)).symm)
    obtain ⟨p, hp⟩ := joined.exists_route ((centers ground).injective.ne e.property)
    refine ⟨{ p with contacts := ?_ }, hp⟩
    rintro a _ ha ⟨b, rfl⟩ hi
    apply p.contacts ha _ hi
    have located : (G.torso π).Incident e b := by
      have proj : π (centers ground b) = b := (ground b).center_mem
      rcases hp ha with he | he
      · obtain rfl := Set.mem_singleton_iff.mp he
        exact hi.imp (fun h => (congrArg π h).trans proj) (fun h => (congrArg π h).trans proj)
      · obtain ⟨c, hc⟩ := Set.mem_iUnion.mp he
        obtain ⟨he, ht, hh⟩ := arm_inside ground hc
        obtain rfl : b = c := proj.symm.trans (hi.elim (fun h => (congrArg π h).symm.trans ht)
          (fun h => (congrArg π h).symm.trans hh))
        exact he
    exact located.elim (fun h => Set.mem_insert_iff.mpr (Or.inl (congrArg (centers ground) h.symm)))
      (fun h => Set.mem_insert_iff.mpr (Or.inr (congrArg (centers ground) h.symm)))
  choose p hp using routes
  exact ⟨centers ground, p, fun _ _ h => (reserved_disjoint ground h).mono (hp _) (hp _)⟩

end TorsoGrounding
end ImmersionAssembly.Multigraph
