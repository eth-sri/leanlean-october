/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Parameter generalization: independent 0 < p < 1 and 1 ≤ q, with no upper bound on q. -/
module

public import Mathlib.Tactic
public import PottsDiscontinuity.FK.ComponentBoundarySupport
public import PottsDiscontinuity.FK.IsolatedBoundaryComponents
public import PottsDiscontinuity.FK.SubgraphComparison

@[expose] public section

namespace PottsDiscontinuity.FK

noncomputable section

private theorem removedEdge_endpoint_not_image_compl_general
    {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : V ↪ W)
    (_hGH : G.map f ≤ H) (B : Set V)
    (hclosed : ∀ ⦃x : V⦄, x ∉ B → ∀ ⦃y : W⦄, H.Adj (f x) y →
      ∃ z : V, f z = y ∧ G.Adj x z)
    (K : RemovedConfiguration H (subgraphRemovedEdges (G.map f) H)) :
    ∀ ⦃e : H.edgeSet⦄, e ∈ K.val → ∀ ⦃w : W⦄, w ∈ e.1 →
      w ∉ f '' Bᶜ := by
  classical
  rintro e he w hw ⟨x, hxB, hfx⟩
  have hnot : e.1 ∉ (G.map f).edgeSet :=
    by grind [mem_subgraphRemovedEdges]
  obtain ⟨⟨a, b⟩, hab⟩ := Sym2.mk_surjective e.1
  have heval : e.1 = Sym2.mk a b := by grind
  have habAdj : H.Adj a b := by
    apply H.mem_edgeSet.mp
    grind
  have hwAB : w = a ∨ w = b := by
    grind
  rcases hwAB with hwa | hwb
  · obtain ⟨z, hzb, hxz⟩ := hclosed hxB (by simpa [(hfx.trans hwa)] using habAdj)
    have hmapAdj : (G.map f).Adj (f x) (f z) :=
      by grind
    have he' : e.1 = Sym2.mk (f x) (f z) := by
      grind
    apply hnot
    simp_all
  obtain ⟨z, hza, hxz⟩ := hclosed hxB (by simpa [(hfx.trans hwb)] using habAdj.symm)
  have hmapAdj : (G.map f).Adj (f x) (f z) :=
    by grind
  have he' : e.1 = Sym2.mk (f x) (f z) := by
    grind
  apply hnot
  simp_all

/-- Frozen configurations in an exterior region pull back to a partition
finer than the partition wiring `B`, for any outer boundary whose boundary
points avoid the embedded complement of `B`. Neighbor closure ensures frozen
removed edges cannot identify a point in that complement. -/
theorem isolatedExtensionPullback_frozenBoundary_partition_le_wired_of_closedInterior
    {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : V ↪ W)
    (hGH : G.map f ≤ H) (B : Set V)
    (hclosed : ∀ ⦃x : V⦄, x ∉ B → ∀ ⦃y : W⦄, H.Adj (f x) y →
      ∃ z : V, f z = y ∧ G.Adj x z)
    (ξ : BoundaryCondition W)
    (hξavoid : ∀ ⦃x : V⦄, x ∉ B → f x ∉ ξ.boundary)
    (K : RemovedConfiguration H (subgraphRemovedEdges (G.map f) H)) :
    (isolatedExtensionPullbackBoundary f (frozenBoundary ξ K.val)).partition ≤
      (BoundaryCondition.wired B).partition := by
  classical
  let D : Set W := (f '' Bᶜ)ᶜ
  have hcomp : componentSetoid H ξ K.val ≤
      (BoundaryCondition.wired (ξ.boundary ∪ D)).partition :=
    by grind [componentSetoid_le_wired_union_of_edge_endpoints, removedEdge_endpoint_not_image_compl_general]
  intro x y hxy
  have hbig  := hcomp (by assumption)
  rcases (by assumption) with
    heq | ⟨hx, hy⟩
  · simp_all
  grind [BoundaryCondition.wired_rel]

end
end PottsDiscontinuity.FK
