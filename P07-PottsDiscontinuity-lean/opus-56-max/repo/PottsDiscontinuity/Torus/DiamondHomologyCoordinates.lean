module

public import PottsDiscontinuity.Torus.DiamondDisplacement
public import PottsDiscontinuity.Torus.RibbonIntersectionBoundary
public import PottsDiscontinuity.Torus.RibbonIntersectionLinear

/-!
# Displacement coordinates of full torus homology

Intersection with the two explicit conserved flows gives the two lifted displacement
coordinates. They descend through actual cellular boundaries and identify the full
capped first homology with the rational coordinate plane.
-/

@[expose] public section

namespace PottsDiscontinuity.Torus

open Module

variable {N M : ℕ}

/-- The full-torus displacement map, expressed by its two intersection coordinates. -/
def fullDiamondDisplacementMap (hN : Even N) (hM : Even M) :
    diamondCycleSpace hN hM (openRCConfig N M) →ₗ[ℚ] (ℚ × ℚ) where
  toFun f := (ribbonIntersection hN hM _ (verticalDiamondCycle hN hM) f,
    -ribbonIntersection hN hM _ (horizontalDiamondCycle hN hM) f)
  map_add' f g := by
    apply Prod.ext
    · simp_all [ribbonIntersection_add_right]
    change -ribbonIntersection hN hM _ _ _ =
      -ribbonIntersection hN hM _ _ f + -ribbonIntersection hN hM _ _ g
    grind [ribbonIntersection_add_right]
  map_smul' c f := by
    apply Prod.ext
    · simp_all [ribbonIntersection_smul_right]
    change -ribbonIntersection hN hM _ _ _ = c * -ribbonIntersection hN hM _ _ f
    grind [ribbonIntersection_smul_right]

theorem fullDiamondDisplacementMap_apply (hN : Even N) (hM : Even M)
    (f : diamondCycleSpace hN hM (openRCConfig N M)) :
    fullDiamondDisplacementMap hN hM f =
      (diamondHorizontalDisplacement (openRCConfig N M) f.val,
        diamondVerticalDisplacement (openRCConfig N M) f.val) := by
  apply Prod.ext
  · exact ribbonIntersection_vertical_eq_displacement hN hM f
  change -ribbonIntersection hN hM _ _ f = _
  grind [ribbonIntersection_horizontal_eq_displacement]

theorem fullDiamondDisplacementMap_vertical (hN : Even N) (hM : Even M) :
    fullDiamondDisplacementMap hN hM (verticalDiamondCycle hN hM) = (0, -(N * M : ℚ)) := by
  rw [fullDiamondDisplacementMap_apply, verticalDiamondCycle_displacement_x,
    verticalDiamondCycle_displacement_y]

theorem fullDiamondDisplacementMap_horizontal (hN : Even N) (hM : Even M) :
    fullDiamondDisplacementMap hN hM (horizontalDiamondCycle hN hM) = (-(N * M : ℚ), 0) := by
  rw [fullDiamondDisplacementMap_apply, horizontalDiamondCycle_displacement_x,
    horizontalDiamondCycle_displacement_y]

theorem ribbonBoundarySpace_le_ker_displacement (hN : Even N) (hM : Even M) :
    ribbonBoundarySpace hN hM (openRCConfig N M) ≤ LinearMap.ker (fullDiamondDisplacementMap hN hM) := by
  intro f hf
  apply Prod.ext
  · change ribbonIntersection hN hM _ _ f = 0
    grind [ribbonIntersection_antisymm, ribbonIntersection_zero_of_mem_boundary]
  change -ribbonIntersection hN hM _ _ f = 0
  grind [ribbonIntersection_antisymm, ribbonIntersection_zero_of_mem_boundary]

/-- Actual displacement descends through the full torus cellular boundary subspace. -/
def fullHomologyDisplacementMap (hN : Even N) (hM : Even M) :
    CappedRibbonHomology hN hM (openRCConfig N M) →ₗ[ℚ] (ℚ × ℚ) :=
  (ribbonBoundarySpace hN hM _).liftQ _
    (ribbonBoundarySpace_le_ker_displacement hN hM)

@[simp] theorem fullHomologyDisplacementMap_mk (hN : Even N) (hM : Even M)
    (f : diamondCycleSpace hN hM (openRCConfig N M)) :
    fullHomologyDisplacementMap hN hM ((ribbonBoundarySpace hN hM (openRCConfig N M)).mkQ f) =
      fullDiamondDisplacementMap hN hM f := rfl

theorem fullHomologyDisplacementMap_surjective (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) : Function.Surjective (fullHomologyDisplacementMap hN hM) := by
  have hn : (N * M) ≠ 0 := by positivity
  rintro ⟨x, y⟩
  refine ⟨(ribbonBoundarySpace hN hM _).mkQ
    ((-y / (N * M)) • verticalDiamondCycle hN hM +
      (-x / (N * M)) • horizontalDiamondCycle hN hM), ?_⟩
  rw [fullHomologyDisplacementMap_mk, map_add, map_smul, map_smul,
    fullDiamondDisplacementMap_vertical, fullDiamondDisplacementMap_horizontal]
  simp_all

theorem fullHomologyDisplacementMap_injective (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) : Function.Injective (fullHomologyDisplacementMap hN hM) := by
  simp_all [finrank_cappedRibbonHomology_open, LinearMap.injective_iff_surjective_of_finrank_eq_finrank, fullHomologyDisplacementMap_surjective]

end PottsDiscontinuity.Torus
