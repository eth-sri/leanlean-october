module

public import OAI.NumberTheory.DirichletL.Hecke.Signal
public import OAI.NumberTheory.DirichletL.ContinuationPolynomialContour

@[expose] public noncomputable section

namespace OAI

open MeasureTheory Set Filter Complex

namespace SevenEighths.HeckeSignalShift

open HeckeFamily HeckeSignal Continuation

section
variable (χ : Character) (H : ℂ → ℂ)

theorem quotient_holomorphic
    (hH : DifferentiableOn ℂ H {s : ℂ | 7/8 < s.re}) {a }
    (ha : 7/8 <a) (hβ : HeckeZeroSupremum.beta < a) :
    DifferentiableOn ℂ (quotient χ H) {s : ℂ | a ≤ s.re ∧ s.re ≤ 2} := by
  intro s hs
  exact ((hH.differentiableAt ((Complex.isOpen_re_gt (7/8)).mem_nhds
    (ha.trans_le hs.1))).mul
    (HeckeReciprocal.reciprocal_differentiableAt χ (hβ.trans_le hs.1))).differentiableWithinAt

theorem quotient_polynomial_bound
    (hb : ∀ s, 7/8<s.re → ‖H s-1‖ ≤ 1/2)
    {a C } (n) (ha : 7/8 <a) (_hC : 0 ≤ C)
    (hR : ∀ s, a ≤ s.re → s.re ≤ 2 →
      ‖HeckeReciprocal.reciprocal χ s‖ ≤ C*(1+|s.im|^n))
    {s } (hs : a ≤ s.re ∧ s.re ≤ 2) :
    ‖quotient χ H s‖ ≤ 3/2 *C *(1+|s.im|^n) := by
  unfold quotient
  rw [norm_mul]
  calc
    _ ≤ _ :=
      mul_le_mul (show ‖H s‖ ≤ 3/2 by
          have ht := norm_add_le (H s-1) (1 : ℂ)
          rw [sub_add_cancel, norm_one] at ht
          grind) (hR s hs.1 hs.2) (norm_nonneg _) (by norm_num)
    _ = _ := by ring

theorem contour_shift_left
    (hH : DifferentiableOn ℂ H {s : ℂ | 7/8<s.re})
    (hb : ∀ s, 7/8<s.re → ‖H s-1‖ ≤ 1/2)
    (c a C) (n) (ha : 7/8 <a) (ha2 : a ≤ 2)
    (hβ : HeckeZeroSupremum.beta < a) (hC : 0 ≤ C)
    (hR : ∀ s, a ≤ s.re → s.re ≤ 2 →
      ‖HeckeReciprocal.reciprocal χ s‖ ≤ C*(1+|s.im|^n))
    {x } (hx : 1 ≤ x) :
    signal χ H c x = 1/(2*Real.pi) *
      ∫ y : ℝ, gaussianContourIntegrand (quotient χ H) c x (a +y*I) := by
  have hx0 : 0 < x := by linarith
  rw [signal_eq_contour χ H c hx0]
  congr 1
  apply Eq.symm
  apply vertical_integral_eq_of_polynomial_gaussian_bound _ n ha2
    (gaussianContourIntegrand_differentiableOn (quotient_holomorphic χ H hH ha hβ) c hx0)
    (C := x^(2+c)*Real.exp ((2-5/6 : ℝ)^2)*(3/2 *C))
  intro b hb' y
  rw [norm_gaussianContourIntegrand _ _ _ _ hx0]
  have hxpow : x^(b+c) ≤ x^(2+c) :=
    Real.rpow_le_rpow_of_exponent_le hx (by grind)
  have he : Real.exp ((b-5/6)^2) ≤ Real.exp ((2-5/6 : ℝ)^2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [hb'.1,hb'.2]
  have hq := quotient_polynomial_bound χ H hb n ha hC hR
    (s := b+y*I) (by simpa using hb')
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
    Complex.ofReal_re, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at hq
  calc
    _ ≤ x^(2+c)*Real.exp ((2-5/6 : ℝ)^2) *
        (3/2 *C *(1+|y|^n))*Real.exp (- y^2) := by gcongr
    _ = _ := by unfold polynomialGaussian; ring

end

def infinityConstant (a C) (n)  :=
  ‖(1/(2*Real.pi) : ℂ)‖*Real.exp ((a-5/6)^2)*(3/2 *C)*
    ∫ y : ℝ, polynomialGaussian n y
