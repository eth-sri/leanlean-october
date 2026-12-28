module

public import OAI.NumberTheory.DirichletL.ContinuationContour
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public noncomputable section

namespace OAI

open MeasureTheory Set Filter Complex

open scoped Topology

namespace SevenEighths.Continuation

section
variable (n : ℕ)

section
variable (y : ℝ)

def polynomialGaussian  :=
  (1+|y|^n)*Real.exp (- y^2)

theorem polynomialGaussian_nonneg : 0 ≤ polynomialGaussian n y := by
  unfold polynomialGaussian
  positivity

end

theorem polynomialGaussian_integrable : Integrable (polynomialGaussian n) := by
  have hp := (integrable_rpow_mul_exp_neg_mul_sq
    (by norm_num : (0 : ℝ)<1) (show (-1 : ℝ)<(n : ℝ) by linarith)).norm
  rw [show (fun y => ‖y^(n : ℝ)*Real.exp (-1*y^2)‖) = fun y => |y|^n*Real.exp (- y^2) by simp] at hp
  convert (integrable_exp_neg_mul_sq (b := 1) (by norm_num)).add hp using 1
  funext y
  simp [polynomialGaussian, add_mul]

theorem polynomialGaussian_tendsto :
    Tendsto (polynomialGaussian n) atTop (𝓝 0) := by
  have hp := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact
    (by norm_num : (0 : ℝ)<1) n
  rw [cocompact_eq_atBot_atTop] at hp
  change Tendsto (fun y => (1+|y|^n)*Real.exp (- y^2)) atTop (𝓝 0)
  simpa [Real.rpow_natCast, add_mul] using (show Tendsto (fun y => Real.exp (- y^2)) atTop (𝓝 0) by simp).add (hp.mono_left le_sup_right)

end

variable (F : ℂ → ℂ) {a b C : ℝ}

theorem vertical_integral_eq_of_even_envelope
    (E) (hE : Integrable E) (heven : ∀ y, E (-y)=E y)
    (hlim : Tendsto E atTop (𝓝 0)) (hab : a ≤ b)
    (hhol : DifferentiableOn ℂ F {s : ℂ | a ≤ s.re ∧ s.re ≤ b})
    (hbound : ∀ x ∈ Icc a b, ∀ y : ℝ, ‖F (x +y*I)‖ ≤ C*E y) :
    ∫ y : ℝ, F (a +y*I) = ∫ y : ℝ, F (b +y*I) := by
  have hc (x : ℝ) (hx : x ∈ Icc a b) : Continuous (fun y : ℝ => F ((x : ℂ)+y*I)) :=
    hhol.continuousOn.comp_continuous (by fun_prop) (by intro y; simpa using hx)
  have hint (x : ℝ) (hx : x ∈ Icc a b) : Integrable (fun y : ℝ => F ((x : ℂ)+y*I)) :=
    (hE.const_mul C).mono' (hc x hx).aestronglyMeasurable (ae_of_all _ (hbound x hx))
  have hhorizontal (sgn : ℝ) (heq : ∀ y, E (sgn*y)=E y) :
      Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, F ((x : ℂ)+ sgn*T *I)) atTop (𝓝 0) := by
    have hnorm (T : ℝ) : ‖∫ x : ℝ in a..b, F ((x : ℂ)+ sgn*T *I)‖ ≤ C*E T*|b-a| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      simpa only [heq, Complex.ofReal_mul] using hbound x (by grind) (sgn*T)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) hnorm
      (by simpa using (hlim.const_mul C).mul_const |b-a|)
  apply vertical_integral_eq_of_horizontal_vanish F hab hhol
    (hint a ⟨le_rfl,hab⟩) (hint b ⟨hab,le_rfl⟩)
  · simpa  using hhorizontal (-1) (by grind)
  · simpa  using hhorizontal 1 (by simp)

theorem vertical_integral_eq_of_polynomial_gaussian_bound (n) (hab : a ≤ b)
    (hhol : DifferentiableOn ℂ F {s : ℂ | a ≤ s.re ∧ s.re ≤ b})
    (hbound : ∀ x ∈ Icc a b, ∀ y : ℝ,
      ‖F (x +y*I)‖ ≤ C*polynomialGaussian n y) :
    ∫ y : ℝ, F (a +y*I) = ∫ y : ℝ, F (b +y*I) :=
  vertical_integral_eq_of_even_envelope F _ (polynomialGaussian_integrable n)
    (by
        intro y
        simp [polynomialGaussian]) (polynomialGaussian_tendsto n) hab hhol hbound
