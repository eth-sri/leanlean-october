module

public import PottsDiscontinuity.Torus.DiamondHomologyCoordinates

/-!
# Intersection is the determinant of lifted displacement

Zero displacement is exactly a full-torus cellular boundary. Subtracting the two
explicit displacement classes therefore reduces any cycle to a boundary, giving
the determinant formula for the alternating intersection pairing.
-/

@[expose] public section

namespace PottsDiscontinuity.Torus

variable {N M : ℕ}

theorem fullDiamondDisplacement_eq_zero_iff (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) (f : diamondCycleSpace hN hM (openRCConfig N M)) :
    fullDiamondDisplacementMap hN hM f = 0 ↔ f ∈ ribbonBoundarySpace hN hM (openRCConfig N M) := by
  constructor
  · intro hf
    have hm : f ∈ LinearMap.ker (ribbonBoundarySpace hN hM _).mkQ := fullHomologyDisplacementMap_injective hN hM hNp hMp (by
          grind [fullHomologyDisplacementMap_mk])
    simp_all
  intro hf
  exact ribbonBoundarySpace_le_ker_displacement hN hM hf

/-- The full-torus cyclic-order form is the displacement determinant divided by NM. -/
theorem ribbonIntersection_mul_area (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (f g : diamondCycleSpace hN hM (openRCConfig N M)) :
    (N * M) * ribbonIntersection hN hM (openRCConfig N M) f g =
      diamondHorizontalDisplacement (openRCConfig N M) f.val *
        diamondVerticalDisplacement (openRCConfig N M) g.val -
      diamondVerticalDisplacement (openRCConfig N M) f.val *
        diamondHorizontalDisplacement (openRCConfig N M) g.val := by
  let X := diamondHorizontalDisplacement _ f.val
  let Y := diamondVerticalDisplacement _ f.val
  let L : ℚ := N * M
  have hn : L ≠ 0 := by positivity
  let r := f + (Y / L) • verticalDiamondCycle hN hM + (X / L) • horizontalDiamondCycle hN hM
  have hr : fullDiamondDisplacementMap hN hM r = 0 := by
    rw [map_add, map_add, map_smul, map_smul, fullDiamondDisplacementMap_apply,
      fullDiamondDisplacementMap_vertical, fullDiamondDisplacementMap_horizontal]
    apply Prod.ext <;> simp 
    all_goals grind
  have he := ribbonIntersection_zero_of_mem_boundary hN hM _ r g ((fullDiamondDisplacement_eq_zero_iff hN hM hNp hMp r).mp hr)
  grind [ribbonIntersection_add_left, ribbonIntersection_smul_left, ribbonIntersection_vertical_eq_displacement, ribbonIntersection_horizontal_eq_displacement]

end PottsDiscontinuity.Torus
