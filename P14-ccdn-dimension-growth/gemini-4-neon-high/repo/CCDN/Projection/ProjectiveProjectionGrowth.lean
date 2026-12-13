/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.ProjectiveSection
public import CCDN.Height.ProjectiveBox
public import CCDN.Projection.BoundedBirationalHypersurfaceProjection
import CCDN.Hypersurface.ProjectiveHypersurfaceDimensionGrowth
import CCDN.Projection.ProjectiveLinearCountTransfer

/-! Quantitative counting step for the constructed birational projection. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def projectionDegreeExponent (m k : ℕ) : ℕ :=
  18 + 3 * m + (m + k + 2) + 2 * (m + k + 2) * (m + 1)

theorem projective_projection_dimension_growth (m k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (I : Ideal (MvPolynomial (Fin (m + k + 2)) ℚ)) (d : ℕ), 5 ≤ d →
      ∀ b : Fin (m + 3) → Fin (m + k + 2) → ℤ,
      (∀ i j, |b i j| ≤ integerBirationalProjectionHeight (m + k + 2) d) →
      ∀ f : MvPolynomial (Fin (m + 3)) ℚ,
      Irreducible f → f.IsHomogeneous d → f.totalDegree = d →
      aeval (fun i => integerLinearForm (b i)) f ∈ I →
      (∀ z : Fin (m + 3) → ℚ, ∀ s : Finset (Fin (m + k + 2) → ℚ),
        (∀ x ∈ s, x ∈ idealZeroLocus I) →
        (∀ x ∈ s, ∀ i, eval x (integerLinearForm (b i)) = z i) →
        s.card ≤ d ^ (m + k + 2)) →
      ∀ B : ℝ, 1 ≤ B →
      (projectiveCount (projectiveIdealZeroLocus I) B : ℝ) ≤
        C * (d : ℝ) ^ projectionDegreeExponent m k * B ^ (m + 1) := by
  obtain ⟨C, hC, hcount⟩ := projective_hypersurface_dimension_growth m
  let N := m + k + 2
  let T : ℝ := N * birationalProjectionHeightConstant N
  have hT : 1 ≤ T := by
    have := birationalProjectionHeightConstant_pos N
    dsimp [T]; exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (by omega) this)
  refine ⟨C * T ^ (m + 1), by positivity, fun I d hd b hb f hf hfhom hfdeg hrel hfiber B hB => ?_⟩
  let H : ℝ := birationalProjectionHeightConstant N * (d : ℝ) ^ (2 * N)
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.succ_le_of_lt (birationalProjectionHeightConstant_pos N))
    (one_le_pow₀ (by exact_mod_cast (show 1 ≤ d by omega)))
  have hbH (i j) : |(b i j : ℝ)| ≤ H :=
    (show |(b i j : ℝ)| ≤ integerBirationalProjectionHeight N d by exact_mod_cast hb i j).trans
      (by dsimp only [H]; exact_mod_cast integerBirationalProjectionHeight_le N d (by omega))
  have hbound := projective_integer_linear_count_transfer (n := m + k + 1) (m := m + 2) I b f
    (hfdeg.symm ▸ hfhom) hrel (d ^ N) hfiber H B (by linarith) hbH
  have hheight : 1 ≤ (N : ℝ) * H * B :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ N by omega)) hH) hB
  have htarget := hcount f (hfdeg.symm ▸ hfhom) hf (by omega) ((N : ℝ) * H * B) hheight
  rw [hfdeg] at htarget
  have hh : (projectiveCount (projectiveIdealZeroLocus I) B : ℝ) ≤
      (d : ℝ) ^ N * (C * (d : ℝ) ^ (18 + 3 * m) * ((N : ℝ) * H * B) ^ (m + 1)) :=
    (show (projectiveCount (projectiveIdealZeroLocus I) B : ℝ) ≤
      (d : ℝ) ^ N * projectiveCount (projectiveZeroLocus f) ((N : ℝ) * H * B) by exact_mod_cast hbound).trans
      (mul_le_mul_of_nonneg_left htarget (by positivity))
  exact hh.trans_eq (by dsimp only [projectionDegreeExponent, H, T, N]; simp only [pow_add, pow_mul, mul_pow]; ring)

end
end CCDN
