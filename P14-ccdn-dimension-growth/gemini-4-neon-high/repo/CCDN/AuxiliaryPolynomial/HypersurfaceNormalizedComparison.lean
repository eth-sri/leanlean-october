/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.AuxiliaryPolynomial.HypersurfaceRankArchimedean
public import CCDN.Determinant.HypersurfaceHeightDeterminant
import CCDN.AuxiliaryPolynomial.HypersurfaceHeightComparison

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem hypersurface_rank_comparison_normalized {r d M s : ℕ}
    (hrpos : 0 < r) (hd : 0 < d) (hdM : d ≤ M)
    (hr : s + (r + 1 + (M - d)).choose (M - d) = (r + 1 + M).choose M)
    (B L A E : ℝ)
    (hcomparison : (r.factorial : ℝ) ^ (1 / (r : ℝ)) / (r + 1 : ℝ) *
        (s : ℝ) ^ (1 + 1 / (r : ℝ)) *
          (Real.log s - (r : ℝ) * (4 * Real.log d + Real.log A) - E) ≤
      Real.log (s.factorial : ℝ) / 2 + (s : ℝ) / 2 * Real.log ((r + 1 + M).choose M : ℝ) +
        s * M * Real.log B - (((r + 1 + M).choose M : ℝ) - s) * Real.log L) :
    (r.factorial : ℝ) ^ (1 / (r : ℝ)) * (s : ℝ) ^ (1 / (r : ℝ)) / ((r + 1 : ℝ) * M) *
      (Real.log s - (r : ℝ) * (4 * Real.log d + Real.log A) -
        (E + (r + 1 : ℝ) * hypersurfaceArchimedeanError r / (r.factorial : ℝ) ^ (1 / (r : ℝ)))) ≤
      Real.log B - ((r + 1 + (M - d)).choose (M - d) : ℝ) / ((M : ℝ) * s) * Real.log L := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast lt_of_lt_of_le (lt_of_lt_of_le hd hdM) (hypersurface_rank_ge_degree_parameter hrpos hd hdM hr)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast lt_of_lt_of_le hd hdM
  have harch := hypersurface_rank_archimedean_error hrpos hd hdM hr
  have hker : ((r + 1 + M).choose M : ℝ) - s = (r + 1 + (M - d)).choose (M - d) := by
    have : (s : ℝ) + ((r + 1 + (M - d)).choose (M - d) : ℝ) = (r + 1 + M).choose M := by exact_mod_cast hr
    linarith
  rw [hker] at hcomparison
  let T := Real.log s - (r : ℝ) * (4 * Real.log d + Real.log A) - E
  let U := (r + 1 : ℝ) * hypersurfaceArchimedeanError r / (r.factorial : ℝ) ^ (1 / (r : ℝ))
  have hraw : (r.factorial : ℝ) ^ (1 / (r : ℝ)) / (r + 1 : ℝ) * (s : ℝ) ^ (1 + 1 / (r : ℝ)) * (T - U) ≤
      s * M * Real.log B - ((r + 1 + (M - d)).choose (M - d) : ℝ) * Real.log L := by
    rw [show (r.factorial : ℝ) ^ (1 / (r : ℝ)) / (r + 1 : ℝ) * (s : ℝ) ^ (1 + 1 / (r : ℝ)) * (T - U) =
      (r.factorial : ℝ) ^ (1 / (r : ℝ)) / (r + 1 : ℝ) * (s : ℝ) ^ (1 + 1 / (r : ℝ)) * T -
        hypersurfaceArchimedeanError r * (s : ℝ) ^ (1 + 1 / (r : ℝ)) by dsimp [U]; field_simp]
    dsimp [T]; linarith
  convert div_le_div_of_nonneg_right hraw (mul_nonneg hM0.le hs0.le) using 1
  · rw [Real.rpow_add hs0, Real.rpow_one]; dsimp [T, U]; field_simp; ring
  · field_simp

def hypersurfaceNormalizedError (n : ℕ) : ℝ :=
  hypersurfaceHeightDeterminantError n +
    (n + 2 : ℝ) * hypersurfaceArchimedeanError (n + 1) / ((n + 1).factorial : ℝ) ^ (1 / (n + 1 : ℝ))

theorem hypersurface_no_auxiliary_normalized_comparison
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {n d M t : ℕ}
    (order : MonomialOrder (Fin (n + 3))) (f : MvPolynomial (Fin (n + 3)) ℤ)
    (hf : f.IsHomogeneous d) (hd : 0 < d) (hdM : d ≤ M)
    (hir : Irreducible (map (Int.castRingHom K) f))
    (H : ℝ) (hH : 1 ≤ H) (hcoeff : CoefficientHeightLE f H)
    {B : ℝ} {z : Fin t → IntPoint (n + 3)} (hzB : IsPrimitiveBoxZeroFamily f B z)
    (hrel : ∀ g : MvPolynomial (Fin (n + 3)) ℤ, g.IsHomogeneous M →
      (∀ i, eval (z i) g = 0) → f ∣ g) :
    ∃ s : ℕ, 0 < s ∧ s + (n + 2 + (M - d)).choose (M - d) = (n + 2 + M).choose M ∧
      ((n + 1).factorial : ℝ) ^ (1 / (n + 1 : ℝ)) * (s : ℝ) ^ (1 / (n + 1 : ℝ)) /
          ((n + 2 : ℝ) * M) *
        (Real.log s - (n + 1 : ℝ) * (4 * Real.log d + Real.log (1 + Real.log H / (d : ℝ) ^ 2)) -
          hypersurfaceNormalizedError n) ≤
        Real.log B - ((n + 2 + (M - d)).choose (M - d) : ℝ) / ((M : ℝ) * s) *
          Real.log |((order.leadingCoeff f : ℤ) : ℝ)| := by
  obtain ⟨s, hs, hr, hc⟩ := hypersurface_no_auxiliary_height_comparison order f hf hd hdM hir H hH hcoeff hzB hrel
  have hnN : n + 1 + 1 = n + 2 := by omega
  have hnR : (n : ℝ) + 1 + 1 = n + 2 := by ring
  refine ⟨s, hs, hr, ?_⟩
  simpa only [hypersurfaceNormalizedError, hnN, Nat.cast_add, Nat.cast_one, hnR] using
    hypersurface_rank_comparison_normalized (r := n + 1) (by omega) hd hdM hr B
      |((order.leadingCoeff f : ℤ) : ℝ)| (1 + Real.log H / (d : ℝ) ^ 2) (hypersurfaceHeightDeterminantError n)
      (by simpa only [hnN, Nat.cast_add, Nat.cast_one, hnR] using hc)

end
end CCDN
