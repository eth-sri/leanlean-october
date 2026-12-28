module

public import PottsDiscontinuity.Bethe.Theorem23GKernel
public import PottsDiscontinuity.Bethe.Theorem23Comparison

/-! # Diagonal estimates for the rescaled Bethe Jacobian -/

@[expose] public section

open Set
open scoped BigOperators

namespace PottsDiscontinuity.Bethe

/-- Exact expression for a rescaled diagonal entry in terms of the counting
function. The two omitted phase derivatives give only a mesh-size error. -/
theorem discreteBetheMatrixATilde_diag_counting {Δ : ℝ} {N n : ℕ}
    (hNnat : 0 < N) (p : Fin n → ℝ) (i : Fin (n / 2)) :
    discreteBetheMatrixATilde Δ N n p i i =
      (p (discreteHalfNextIndex n i) - p (discreteHalfIndex n i)) *
        (N * (2 * Real.pi) *
            betheCountingDerivative Δ N n p (p (discreteHalfIndex n i)) -
          thetaPartialFirst Δ (p (discreteHalfIndex n i)) (p (discreteHalfIndex n i)) -
          thetaPartialSecond Δ (p (discreteHalfIndex n i))
            (p (Fin.rev (discreteHalfIndex n i)))) := by
  classical
  rw [discreteBetheMatrixATilde, discreteBetheMatrixB, Matrix.mul_diagonal]
  simp  [discreteBetheMatrixA]
  change _ = _ * (N * (2 * Real.pi) *
    ((1 + (∑ ell, thetaPartialFirst Δ _ _) / N) /
      (2 * Real.pi)) - _ - _)
  field_simp
  ring
/-- The counting derivative has its reciprocal-gap value at an interior point
between two consecutive roots. -/
theorem exists_betheCountingDerivative_half_mean {Δ : ℝ} (hΔ : Δ < -1)
    {N n : ℕ} (hN : 0 < N) (p : Fin n → ℝ) (hp : p ∈ S_n n)
    (hBE : DiscreteBetheEquation Δ N n p) (i : Fin (n / 2)) :
    ∃ ξ ∈ Ioo (p (discreteHalfIndex n i)) (p (discreteHalfNextIndex n i)),
      betheCountingDerivative Δ N n p ξ =
        1 / (N * (p (discreteHalfNextIndex n i) - p (discreteHalfIndex n i))) := by
  have hlt : discreteHalfIndex n i < discreteHalfNextIndex n i := by
    change i.val < i.val + 1
    omega
  obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope
    _ (betheCountingDerivative Δ N n p)
    (hp.2.1 hlt) (continuous_iff_continuousAt.2 fun x =>
        (hasDerivAt_betheCountingFunction hΔ N n p x).continuousAt).continuousOn
    (by grind [hasDerivAt_betheCountingFunction])
  rw [betheCountingFunction_root_value hN p hBE,
    betheCountingFunction_root_value hN p hBE, ← sub_div] at heq
  have hdiff : discreteBetheIndex n (discreteHalfNextIndex n i) -
      discreteBetheIndex n (discreteHalfIndex n i) = 1 := by
    simp_all [discreteBetheIndex, discreteHalfNextIndex, discreteHalfIndex]
  grind

/-- Uniform diagonal approximation. A Bethe solution and an `O(1/N)` mesh
already suffice: the mean-value identity replaces the source's intermediate
rho-dependent calculation. -/
theorem exists_uniform_rescaled_diagonal_estimate {Δ₀ : ℝ} (hΔ₀ : Δ₀ < -1) :
    ∃ C : ℝ, 0 < C ∧ ∀ Δ ≤ Δ₀, ∀ (N n : ℕ), 0 < N → 2 * n ≤ N →
      ∀ (p : Fin n → ℝ), p ∈ S_n n → DiscreteBetheEquation Δ N n p →
      ∀ D : ℝ, 0 ≤ D →
      (∀ i : Fin (n / 2), p (discreteHalfNextIndex n i) -
        p (discreteHalfIndex n i) ≤ D / N) →
      ∀ i : Fin (n / 2),
        |discreteBetheMatrixATilde Δ N n p i i - 2 * Real.pi| ≤
          C * (D ^ 2 + D) / N := by
  obtain ⟨L, hL, hLip⟩ := exists_uniform_countingDerivative_lipschitz hΔ₀
  obtain ⟨B, hB, hbound⟩ := exists_uniform_d1Theta_bounds hΔ₀
  let C := 2 * Real.pi * L + 2 * B
  refine ⟨C, by positivity, fun Δ hΔ N n hN hs p hp hBE D hD hmesh i => ?_⟩
  let a := p (discreteHalfIndex n i)
  let b := p (discreteHalfNextIndex n i)
  let d := b - a
  have hd : 0 < d := sub_pos.mpr (hp.2.1 (by
    change i.val < i.val + 1
    omega))
  have hdm  := hmesh i
  obtain ⟨ξ, hξ, hmean⟩ := exists_betheCountingDerivative_half_mean (lt_of_le_of_lt hΔ hΔ₀) hN p hp hBE i
  have ha := hp.1 (discreteHalfIndex n i)
  have hb := hp.1 (discreteHalfNextIndex n i)
  have hlip := hLip Δ hΔ N n hN p hp hs a (by
      grind) ξ (by
      grind)
  have hdist : |a - ξ| ≤ d := by
    grind
  have hfirst : |2 * Real.pi * N * d *
      (betheCountingDerivative Δ N n p a - betheCountingDerivative Δ N n p ξ)| ≤
      (2 * Real.pi * L) * D ^ 2 / N := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hm := mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left hdist hL.le))
      (by positivity : 0 ≤ 2 * Real.pi * N * d)
    have hsq : d ^ 2 ≤ (D / N) ^ 2 := by gcongr
    calc
      _ ≤ (2 * Real.pi * (N : ℝ) * L) * d ^ 2 := by linarith
      _ ≤ (2 * Real.pi * (N : ℝ) * L) * (D / (N : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hsq
        (by positivity : 0 ≤ 2 * Real.pi * (N : ℝ) * L)
      _ = _ := by field_simp
  have hba : |thetaPartialFirst Δ a a| ≤ B := (hbound Δ hΔ).1 a ⟨ha.1.le, ha.2.le⟩ a ⟨ha.1.le, ha.2.le⟩ |>.1
  have hrev := hp.1 (Fin.rev (discreteHalfIndex n i))
  have hbs : |thetaPartialSecond Δ a (p (Fin.rev (discreteHalfIndex n i)))| ≤ B := by
    grind [thetaPartialSecond_eq_neg_d1Theta]
  have hsecond : |d * (thetaPartialFirst Δ a a +
      thetaPartialSecond Δ a (p (Fin.rev (discreteHalfIndex n i))))| ≤
      (2 * B) * D / (N : ℝ) := by
    rw [abs_mul, abs_of_pos hd]
    calc
      _ ≤ d * (|thetaPartialFirst Δ a a| +
          |thetaPartialSecond Δ a (p (Fin.rev (discreteHalfIndex n i)))|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) hd.le
      _ ≤ d * (B + B) := by gcongr
      _ ≤ (D / (N : ℝ)) * (B + B) := by gcongr
      _ = _ := by ring
  have hid : discreteBetheMatrixATilde Δ N n p i i - 2 * Real.pi =
      2 * Real.pi * (N : ℝ) * d *
        (betheCountingDerivative Δ N n p a - betheCountingDerivative Δ N n p ξ) -
      d * (thetaPartialFirst Δ a a +
        thetaPartialSecond Δ a (p (Fin.rev (discreteHalfIndex n i)))) := by
    grind [discreteBetheMatrixATilde_diag_counting]
  calc
    _ ≤ _ := by grind 
    _ ≤ (2 * Real.pi * L) * D ^ 2 / (N : ℝ) + (2 * B) * D / (N : ℝ) :=
      add_le_add hfirst hsecond
    _ ≤ C * (D ^ 2 + D) / (N : ℝ) := by
      rw [← add_div]
      apply (div_le_div_iff_of_pos_right (by exact_mod_cast hN)).2
      nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * Real.pi * L) hD) (by norm_num : (0:ℝ) ≤ 1),
        mul_nonneg hB.le (sq_nonneg D)]

end PottsDiscontinuity.Bethe
