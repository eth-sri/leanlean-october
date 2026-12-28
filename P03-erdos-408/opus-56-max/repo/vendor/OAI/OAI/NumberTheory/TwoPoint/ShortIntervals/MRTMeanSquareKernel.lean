module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace OAI.TwoPointCorrelations

open MeasureTheory Set

/-- The integrable exponential time weight, with angular frequency `ω`. -/
noncomputable def mrtMeanSquareKernel (T ω t)  :=
  Real.exp (-|t| / T) * Complex.exp ((ω * t : ℝ) * Complex.I)

section
variable {T : ℝ} (ω : ℝ) {t : ℝ}

lemma mrtMeanSquareKernel_right (ht : 0 ≤ t) :
    mrtMeanSquareKernel T ω t =
      Complex.exp (((-(1 / T) : ℝ) + ω * Complex.I) * t) := by
  simp only [mrtMeanSquareKernel, abs_of_nonneg ht,
    Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_one]
  congr 1
  ring

lemma mrtMeanSquareKernel_left (ht : t ≤ 0) :
    mrtMeanSquareKernel T ω t =
      Complex.exp (((1 / T : ℝ) + ω * Complex.I) * t) := by
  simp only [mrtMeanSquareKernel, abs_of_nonpos ht, neg_neg,
    Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_one]
  congr 1
  ring

end

lemma mrtMeanSquareKernel_integrable {T } (hT : 0 < T) (ω) :
    Integrable (mrtMeanSquareKernel T ω) := by
  have hr : IntegrableOn (mrtMeanSquareKernel T ω) (Ioi 0) := by
    apply (integrableOn_exp_mul_complex_Ioi
      (a := -(1 / T) + ω * Complex.I)
      (by simpa using neg_lt_zero.mpr (one_div_pos.mpr hT)) 0).congr_fun
        (fun t ht => ?_) measurableSet_Ioi
    simpa using (mrtMeanSquareKernel_right ω ht.le).symm
  have hl : IntegrableOn (mrtMeanSquareKernel T ω) (Iic 0) := by
    apply (integrableOn_exp_mul_complex_Iic
      (a := (1 / T : ℝ) + ω * Complex.I)
      (by simpa using one_div_pos.mpr hT) 0).congr_fun
        (fun t ht => ?_) measurableSet_Iic
    exact (mrtMeanSquareKernel_left ω ht).symm
  simpa  using hl.union hr

/-- Exact quadratic-decay Fourier transform, without an asymptotic constant. -/
theorem integral_mrtMeanSquareKernel {T } (hT : 0 < T) (ω) :
    ∫ t : ℝ, mrtMeanSquareKernel T ω t =
      (2 * T / (1 + T ^ 2 * ω ^ 2) : ℝ) := by
  rw [← integral_add_compl measurableSet_Iic (mrtMeanSquareKernel_integrable hT ω), compl_Iic, show ∫ t in Iic 0, mrtMeanSquareKernel T ω t = 1 / ((1 / T : ℝ) + ω * Complex.I) by
      calc
        _ = _ := by
          apply setIntegral_congr_fun measurableSet_Iic
          intro t ht
          exact mrtMeanSquareKernel_left ω ht
        _ = _ := by
          simpa using integral_exp_mul_complex_Iic
            (a := (1 / T : ℝ) + ω * Complex.I)
            (by simpa using one_div_pos.mpr hT) 0, show ∫ t in Ioi 0, mrtMeanSquareKernel T ω t = -1 / (-(1 / T) + ω * Complex.I) by
      calc
        _ = _ := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro t ht
          simpa using mrtMeanSquareKernel_right ω ht.le
        _ = _ := by
          simpa using integral_exp_mul_complex_Ioi
            (a := -(1 / T) + ω * Complex.I)
            (by simpa using neg_lt_zero.mpr (one_div_pos.mpr hT)) 0]
  have hTp : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hp1 : 1 + (T : ℂ) * (ω : ℂ) * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hm1 : -1 + (T : ℂ) * (ω : ℂ) * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  push_cast
  field_simp
  ring_nf
  field_simp [hp1, hm1, show 1 + (T : ℂ) ^ 2 * (ω : ℂ) ^ 2 ≠ 0 by exact_mod_cast by positivity]
  ring_nf
  simp only [Complex.I_sq]
  ring
