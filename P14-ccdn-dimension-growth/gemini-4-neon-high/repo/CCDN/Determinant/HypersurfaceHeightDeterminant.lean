/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Determinant.HypersurfaceDeterminantRank
public import CCDN.Height.CountingHypotheses
public import CCDN.Plane.IntegerPlaneLogHeight
import CCDN.AuxiliaryPolynomial.HypersurfaceBadPrimeCoordinates

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Finset

def hypersurfaceHeightDeterminantError (n : ℕ) : ℝ :=
  hypersurfaceDeterminantError n +
    (n + 1 : ℝ) * (Real.log (hypersurfaceHeightConstant (n + 3)) + 2 * mertensError + 1)

theorem hypersurface_determinant_log_lower_height
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {n s N d M : ℕ} (hs : 0 < s)
    (f : MvPolynomial (Fin (n + 3)) ℤ) (hf : f.IsHomogeneous d) (hd : 0 < d)
    (hir : Irreducible (map (Int.castRingHom K) f))
    (H : ℝ) (hH : 1 ≤ H) (hcoeff : CoefficientHeightLE f H)
    {F : Fin N → MvPolynomial (Fin (n + 3)) ℤ} {z : Fin s → IntPoint (n + 3)}
    (hev : IsIndependentEvaluation f M F z) :
    factorialRoot n / (n + 2 : ℝ) *
      (s : ℝ) ^ (1 + 1 / (n + 1 : ℝ)) *
        (Real.log s - (n + 1 : ℝ) * (4 * Real.log d + Real.log (1 + Real.log H / (d : ℝ) ^ 2)) -
          hypersurfaceHeightDeterminantError n) ≤
      Real.log (Int.Matrix.minorGcd (Matrix.of fun i j => eval (z i) (F j))) := by
  classical
  have hdeg : f.totalDegree = d := hf.totalDegree (ne_zero_of_irreducible_map hir)
  obtain ⟨bad, hmem, hcharge⟩ := exists_fin_hypersurface_bad_prime_charge f hir (hdeg ▸ hd) H hH hcoeff
  rw [hdeg] at hmem hcharge
  have hlower := hypersurface_determinant_log_lower_at_rank hs f hf hd F hev.isHomogeneous z
    hev.primitive hev.eval_eq_zero hev.rows_linearIndependent bad
    fun p _ hp hcut => hasGoodReduction_of_not_mem hmem p (mem_sdiff.mp hp).2 hcut
  unfold hypersurfaceRankLowerBound at hlower
  have hc : 0 < hypersurfaceHeightConstant (n + 3) := zero_lt_one.trans_le (hypersurfaceHeightConstant_one_le _)
  have hh : 0 < 1 + Real.log H / (d : ℝ) ^ 2 := by linarith [div_nonneg (Real.log_nonneg hH) (sq_nonneg (d : ℝ))]
  rw [Real.log_mul hc.ne' hh.ne'] at hcharge
  have := mul_le_mul_of_nonneg_left hcharge
    (show 0 ≤ ((n + 1).factorial : ℝ) ^ (1 / (n + 1 : ℝ)) / (n + 2 : ℝ) * (s : ℝ) ^ (1 + 1 / (n + 1 : ℝ)) * (n + 1 : ℝ) by positivity)
  unfold hypersurfaceHeightDeterminantError; nlinarith

end
end CCDN
