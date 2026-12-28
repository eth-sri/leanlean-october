module

public import PottsDiscontinuity.Torus.RibbonIntersection

/-!
# Cellular boundaries are the intersection radical

For a capped boundary, its corner primitive differs from the boundary-cycle value
by one potential per primal vertex. Its intersection coefficient is therefore a
vertex coboundary and pairs to zero with every conserved flow.
-/

@[expose] public section

open Finset PottsDiscontinuity.SixVertex

namespace PottsDiscontinuity.Torus

variable {N M : ℕ}

theorem ribbonBoundaryOf_pairing (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (d : DirectedDart (checkerArrows N M)) :
    ribbonBoundaryOf hN hM A (ribbonEdgePairing hN hM A d) =
      ribbonBoundaryOf hN hM A ((faceRotation hN hM).symm d) := by
  have he := ribbonBoundaryOf_step hN hM A ((faceRotation hN hM).symm d)
  change ribbonBoundaryOf hN hM A
    (ribbonEdgePairing hN hM A _) = _ at he
  grind

theorem ribbonHalfFlow_faceBoundary (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (F : RibbonBoundaryComponent hN hM A → ℚ) (d : DirectedDart (checkerArrows N M)) :
    ribbonHalfFlow hN hM A (ribbonFaceBoundary hN hM A F) d =
      F (ribbonBoundaryOf hN hM A (ribbonEdgePairing hN hM A d)) -
        F (ribbonBoundaryOf hN hM A d) := by
  obtain ⟨⟨v, b⟩, rfl⟩ := (ribbonEndEquiv hN hM).surjective d
  rw [ribbonHalfFlow_end, ribbonEdgePairing_end]
  cases ha : A v
  · simp_all
  rw [extendDiamondChain_open A _ v ha]
  have hc : ribbonFaceBoundary hN hM A F ⟨v, ha⟩ =
      F _ -
        F _ := rfl
  grind

theorem exists_intersection_potential_of_faceBoundary (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (f : diamondCycleSpace hN hM A)
    (F : RibbonBoundaryComponent hN hM A → ℚ) (hF : ribbonFaceBoundary hN hM A F = f.val) :
    ∃ g : FaceVertex N M true → ℚ,
      diamondCoboundary hN hM A g = ribbonIntersectionCoefficient hN hM A f := by
  let H := fun d => ribbonCornerPrimitive hN hM A f d - F (ribbonBoundaryOf hN hM A d)
  have hi : ∀ d, H ((faceRotation hN hM).symm d) = H d := by
    grind [ribbonCornerPrimitive_rotation_sub, ribbonHalfFlow_faceBoundary, ribbonBoundaryOf_pairing]
  let g := fun v => H (ribbonVertexDart hN hM v)
  have hg : ∀ d, H d = g (ribbonFace hN hM d) := by
    intro d
    apply sameCycle_invariant (faceRotation hN hM) H (by
        grind [Equiv.symm_apply_apply])
    grind [sameCycle_faceRotation, ribbonFace_vertexDart, ribbonFace]
  refine ⟨g, ?_⟩
  funext e
  have h₀ := hg (ribbonEndEquiv hN hM (e.val, false))
  have h₁ := hg (ribbonEndEquiv hN hM (e.val, true))
  simp  at h₀ h₁
  have he := congrFun hF e
  change F _ -
    F _ = f.val e at he
  change g _ - g _ =
    ribbonCornerPrimitive hN hM A f _ -
      ribbonCornerPrimitive hN hM A f _ - f.val e
  linarith

/-- Every actual capped boundary pairs to zero with every conserved indexed flow. -/
theorem ribbonIntersection_zero_of_mem_boundary (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (f g : diamondCycleSpace hN hM A)
    (hf : f ∈ ribbonBoundarySpace hN hM A) : ribbonIntersection hN hM A f g = 0 := by
  obtain ⟨F, he⟩ := hf
  obtain ⟨p, hp⟩ := exists_intersection_potential_of_faceBoundary hN hM A f F (congrArg Subtype.val he)
  unfold ribbonIntersection
  rw [← hp]
  have he := diamondBoundary_pairing hN hM A p g.val
  have hz : diamondBoundary hN hM A g.val = 0 := g.property
  simp_all

end PottsDiscontinuity.Torus
