module

public import OAI.NumberTheory.DirichletL.Detector.Row
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public noncomputable section

namespace OAI

open MeasureTheory

namespace SevenEighths.ProbeRow

open CubicEisenstein

local notation "O" => ActualEisensteinCubic.O

theorem fullIdealWeight_norm_eq_of_re (s t) (h : s.re = t.re) (I : Ideal O) :
    ‖fullIdealWeight s I‖ = ‖fullIdealWeight t I‖ := by
  by_cases hI : I = 0
  · simp [hI, fullIdealWeight]
  · exact (norm_fullIdealWeight s ⟨I, hI⟩).trans
      ((by grind : _ = _).trans (norm_fullIdealWeight t ⟨I, hI⟩).symm)

theorem fullIdealWeight_continuous (I : Ideal O) : Continuous (fun t => fullIdealWeight t I) := by
  by_cases hI : I = 0
  · simp only [hI, fullIdealWeight]
    exact continuous_const
  · simp only [fullIdealWeight, ite_eq_right hI]
    exact continuous_id.neg.const_cpow (Or.inl (by
        exact_mod_cast (Ideal.absNorm_ne_zero_iff I).mpr
          (Ring.HasFiniteQuotients.finiteQuotient hI)))

section
variable (σ : ℝ)

def rowMajorant (p : Ideal O × Ideal O)  :=
  2 * (‖fullIdealWeight σ p.1‖ * ‖fullIdealWeight (3 * σ) p.2‖)

theorem rowMajorant_summable (hσ : 1 < σ) : Summable (rowMajorant σ) := ((fullIdealWeight_summable_norm σ hσ).mul_of_nonneg
    (fullIdealWeight_summable_norm (3 * σ) (by
        norm_num
        linarith))
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).mul_left 2

end

theorem spectralSummand_vertical_bound (S) (D)
    (Ψ) (hΨ : ∀ a, ‖Ψ a‖ ≤ 1) (σ y : ℝ) (p) :
    ‖spectralSummand S D Ψ ((σ : ℂ) + y * Complex.I) p.1 p.2‖ ≤ rowMajorant σ p := by
  simpa only [rowMajorant, fullIdealWeight_norm_eq_of_re _ _ (show ((σ : ℂ) + y * Complex.I).re = (σ : ℂ).re by simp),
    fullIdealWeight_norm_eq_of_re _ _ (show (3 * ((σ : ℂ) + y * Complex.I)).re = (3 * (σ : ℂ)).re by simp)] using
    spectralSummand_norm_le S D Ψ hΨ (σ + y * Complex.I) p.1 p.2

theorem verticalKernel_norm (Z : ℝ) (hZ : 0 < Z) (σ y : ℝ) :
    ‖(Z : ℂ) ^ ((σ : ℂ) + y * Complex.I) *
      Complex.exp (((σ : ℂ) + y * Complex.I) ^ 2)‖ =
      Z ^ σ * Real.exp (σ ^ 2) * Real.exp (-1 * y ^ 2) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hZ, Complex.norm_exp, show ((σ + y * Complex.I) ^ 2).re = σ ^ 2 + -1 * y ^ 2 by
      simp [pow_two, Complex.mul_re, Complex.mul_im]
      ring, Real.exp_add]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  ring

theorem spectralRow_vertical_integrable (S) (D)
    (Ψ) (hΨ : ∀ a, ‖Ψ a‖ ≤ 1) (σ : ℝ) (hσ : 1 < σ)
    (Z : ℝ) (hZ : 0 < Z) :
    Integrable (fun y : ℝ => Z ^ (σ + y * Complex.I) *
      Complex.exp ((σ + y * Complex.I) ^ 2) *
      spectralRow S D Ψ (σ + y * Complex.I)) := by
  let B : ℝ := ∑' p, rowMajorant σ p
  have hg := (integrable_exp_neg_mul_sq (b := 1) (by norm_num)).const_mul
    (Z ^ σ * Real.exp (σ ^ 2) * B)
  have hc : Continuous (fun y : ℝ => (σ : ℂ) + y * Complex.I) := by fun_prop
  have hk := (hc.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hZ.ne'))).mul ((hc.pow 2).cexp)
  apply hg.mono' (hk.mul (by
      apply continuous_tsum _ (rowMajorant_summable σ hσ)
        (fun p y => spectralSummand_vertical_bound S D Ψ hΨ σ y p)
      intro p
      have hc : Continuous (fun y : ℝ => (σ : ℂ) + y * Complex.I) := by fun_prop
      exact continuous_const.mul ((fullIdealWeight_continuous p.1).comp hc |>.mul
        ((fullIdealWeight_continuous p.2).comp (continuous_const.mul hc))))).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro y
  dsimp only [Pi.mul_apply, Pi.pow_apply]
  rw [norm_mul, verticalKernel_norm Z hZ σ y]
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (by
          have hs := spectralRow_summable S D Ψ hΨ (σ + y * Complex.I) (by simpa using hσ)
          exact (norm_tsum_le_tsum_norm hs.norm).trans
            (hs.norm.tsum_le_tsum (spectralSummand_vertical_bound S D Ψ hΨ σ y)
              (rowMajorant_summable σ hσ)))
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hZ.le _) (Real.exp_pos _).le) (Real.exp_pos _).le)
    _ = _ := by ring
