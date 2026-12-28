module

public import OAI.NumberTheory.DirichletL.Detector.RowInterchange
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

@[expose] public noncomputable section

namespace OAI

open MeasureTheory

namespace SevenEighths.ProbePhysical

section
variable (y : ℝ)

def gaussianMellinProfile  :=
  (1/(2*Real.pi):ℝ) * Real.pi ^(1/2:ℂ)*
    Complex.exp (- Complex.log y ^2/4)

lemma gaussianMellin_inversion (hy : 0<y) (σ : ℝ) :
    (1/(2*Real.pi):ℝ) *
      ∫v : ℝ, y ^(-(σ +v*Complex.I))*Complex.exp ((σ +v*Complex.I)^2) =
      gaussianMellinProfile y := by
  rw [show ∫v : ℝ,(y:ℂ)^(-((σ:ℂ)+v*Complex.I))*Complex.exp (((σ:ℂ)+v*Complex.I)^2) = (Real.pi:ℂ)^(1/2:ℂ)*Complex.exp (- Complex.log (y:ℂ) ^2/4) by
      have hi (v : ℝ) :
          y^(-(σ+v*Complex.I))*Complex.exp ((σ+v*Complex.I)^2)=
          Complex.exp (-1 *v^2+
            Complex.I*(2*σ-Complex.log y) *v+
            (σ^2-Complex.log y*σ)) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),←Complex.exp_add]
        congr 1
        ring_nf
        simp only [Complex.I_sq]
        ring
      simp_rw [hi]
      rw [integral_cexp_quadratic (by norm_num)]
      congr 1
      · norm_num
      · congr 1
        ring_nf
        simp only [Complex.I_sq]
        ring]
  exact mul_assoc _ _ _ |>.symm

end

lemma gaussian_completed_norm_power (a b Z : ℝ) (ha : 0<a) (hb : 0<b) (hZ : 0<Z) (t : ℂ) :
    (Z:ℂ)^t*((a:ℂ)^(-t)*(b:ℂ)^(-(3*t)))=((a*b^3/Z:ℝ):ℂ)^(-t) := by
  rw [Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg (mul_pos ha (pow_pos hb 3)).le hZ.le, Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg ha.le (pow_pos hb 3).le, show ((b^3:ℝ):ℂ)^(-t)=b^(3* -t) by
      simpa  using
        (Complex.cpow_mul_ofReal_nonneg hb.le 3 (-t)).symm,Complex.cpow_neg Z,div_inv_eq_mul]
  grind
