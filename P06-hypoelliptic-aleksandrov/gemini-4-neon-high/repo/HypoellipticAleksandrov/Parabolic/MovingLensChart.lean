module

public import HypoellipticAleksandrov.Parabolic.MovingLensGeometry

/-!
# Moving-lens chart geometry

This module records the time-preserving chart which normalizes a moving lens
to the unit parabolic cylinder.  It is purely set-theoretic Euclidean geometry.
-/

@[expose] public section

namespace HypoellipticAleksandrov.Parabolic
open PDE Real

variable {d : Nat} {xi eps : Real} {y : Vec d} {z : TimeVelocity d}

noncomputable section

/-- The time-preserving chart which normalizes moving-lens velocity displacement. -/
def movingLensChart {d : Nat} (xi eps : Real) (y : Vec d) :
    TimeVelocity d → TimeVelocity d :=
  fun z => (z.1,
    (sqrt (movingLensDenominator xi eps z.1))⁻¹ •
      movingLensDisplacement y z)

/-- The inverse time-preserving chart from the normalized velocity coordinate. -/
def movingLensChartInv {d : Nat} (xi eps : Real) (y : Vec d) :
    TimeVelocity d → TimeVelocity d :=
  fun z => (z.1,
    z.1 • y + sqrt (movingLensDenominator xi eps z.1) • z.2)

private theorem movingLensDisplacement_chartInv {d : Nat} (xi eps : Real)
    (y : Vec d) (z : TimeVelocity d) :
    movingLensDisplacement y (movingLensChartInv xi eps y z) =
      sqrt (movingLensDenominator xi eps z.1) • z.2 := by
  ext i
  simp only [movingLensDisplacement, movingLensChartInv,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem movingLensChart_velocity_sq (hxi : 0 ≤ xi) (heps : 0 < eps) (hz : 0 ≤ z.1) :
    vecNormSq (movingLensChart xi eps y z).2 =
      vecNormSq (movingLensDisplacement y z) /
        movingLensDenominator xi eps z.1 := by
  have hden :=
    movingLensDenominator_pos hxi heps hz
  change vecNormSq
      ((sqrt (movingLensDenominator xi eps z.1))⁻¹ •
        movingLensDisplacement y z) =
    vecNormSq (movingLensDisplacement y z) /
      movingLensDenominator xi eps z.1
  rw [vecNormSq_smul, inv_pow, sq_sqrt hden.le, div_eq_mul_inv]
  ring

private theorem movingLensChartInv_displacement_sq (hxi : 0 ≤ xi) (heps : 0 < eps)
    (hz : 0 ≤ z.1) :
    vecNormSq (movingLensDisplacement y (movingLensChartInv xi eps y z)) =
      movingLensDenominator xi eps z.1 * vecNormSq z.2 := by
  have hden :=
    movingLensDenominator_pos hxi heps hz
  rw [movingLensDisplacement_chartInv, vecNormSq_smul, sq_sqrt hden.le]

/-- Applying the inverse chart after the moving-lens chart recovers a nonnegative-time
point. -/
@[simp] theorem movingLensChartInv_apply_movingLensChart
    (hxi : 0 ≤ xi) (heps : 0 < eps) (hz : 0 ≤ z.1) :
    movingLensChartInv xi eps y (movingLensChart xi eps y z) = z := by
  have hden :=
    movingLensDenominator_pos hxi heps hz
  have hsqrt :=
    sqrt_pos.2 hden
  apply Prod.ext
  · rfl
  · ext i
    change (z.1 • y + sqrt (movingLensDenominator xi eps z.1) •
        ((sqrt (movingLensDenominator xi eps z.1))⁻¹ •
          (z.2 - z.1 • y))) i = z.2 i
    rw [smul_smul, mul_inv_cancel₀ hsqrt.ne', one_smul]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Applying the moving-lens chart after its inverse recovers a nonnegative-time
normalized point. -/
@[simp] theorem movingLensChart_apply_movingLensChartInv
    (hxi : 0 ≤ xi) (heps : 0 < eps) (hz : 0 ≤ z.1) :
    movingLensChart xi eps y (movingLensChartInv xi eps y z) = z := by
  have hden :=
    movingLensDenominator_pos hxi heps hz
  have hsqrt :=
    sqrt_pos.2 hden
  apply Prod.ext
  · rfl
  · ext i
    change ((sqrt (movingLensDenominator xi eps z.1))⁻¹ •
        movingLensDisplacement y (movingLensChartInv xi eps y z)) i = z.2 i
    rw [movingLensDisplacement_chartInv, smul_smul, inv_mul_cancel₀ hsqrt.ne', one_smul]

/-- The chart maps the closed moving lens exactly onto the closed unit cylinder. -/
theorem movingLensChart_image_closed
    {d : Nat} {xi eps tau : Real} {y : Vec d}
    (hxi : 0 ≤ xi) (heps : 0 < eps) :
    movingLensChart xi eps y '' movingLensClosed xi eps tau y =
      closedParabolicCylinder tau (0 : Vec d) := by
  apply Set.Subset.antisymm
  · rintro q ⟨z, hz, rfl⟩
    rw [mem_closedParabolicCylinder_iff]
    refine ⟨hz.1, hz.2.1, ?_⟩
    have hden :=
      movingLensDenominator_pos hxi heps hz.1
    have hvelocity : vecNormSq (movingLensChart xi eps y z).2 ≤ 1 := by
      rw [movingLensChart_velocity_sq hxi heps hz.1]
      exact (div_le_one₀ hden).mpr (by simpa using hz.2.2)
    simpa [euclideanClosedBall, euclideanSqDist] using hvelocity
  · intro q hq
    rw [mem_closedParabolicCylinder_iff] at hq
    refine ⟨movingLensChartInv xi eps y q, ?_, ?_⟩
    · refine ⟨hq.1, hq.2.1, ?_⟩
      have hden :=
        movingLensDenominator_pos hxi heps hq.1
      have hvelocity : vecNormSq q.2 ≤ 1 := by
        simpa [euclideanClosedBall, euclideanSqDist] using hq.2.2
      change vecNormSq (movingLensDisplacement y (movingLensChartInv xi eps y q)) ≤
        movingLensDenominator xi eps q.1
      rw [movingLensChartInv_displacement_sq hxi heps hq.1]
      simpa using mul_le_mul_of_nonneg_left hvelocity hden.le
    · exact movingLensChart_apply_movingLensChartInv hxi heps hq.1

end

end HypoellipticAleksandrov.Parabolic
