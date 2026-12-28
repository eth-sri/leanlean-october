module

public import DOZZ.Hypergeom.Planar.TaylorFiniteDifference
public import DOZZ.Hypergeom.ODE.ConnectionAnalyticContinuation
public import DOZZ.Hypergeom.ODE.PathLift
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
public import DOZZ.Hypergeom.ODE.PathContinuation
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.RingTheory.Binomial
import Mathlib.Analysis.Analytic.Binomial

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace DOZZ.Proofs

/-- The four-direction discrete Laplacian of the corrected Taylor integral kernel, divided by
the squared step. -/
def planarTaylorDiscreteQuotient (k β : ℝ) (t : ℝ) (u : ℂ) : ℝ :=
  (DOZZ.planarTaylorRemainder k β (1 + (t : ℂ)) u +
    DOZZ.planarTaylorRemainder k β (1 - (t : ℂ)) u +
    DOZZ.planarTaylorRemainder k β (1 + (t : ℂ) * Complex.I) u +
    DOZZ.planarTaylorRemainder k β (1 - (t : ℂ) * Complex.I) u -
    4 * DOZZ.planarTaylorRemainder k β 1 u) / t ^ 2

def planarTaylorLinearCounterterm_TaylorDiscreteLaplacian (u z : ℂ) : ℝ :=
  (z / u + star z / star u).re

def planarTaylorNumerator (k : ℝ) (z u : ℂ) : ℝ :=
  ‖u - z‖ ^ k - ‖u‖ ^ k +
    (k / 2) * ‖u‖ ^ k * planarTaylorLinearCounterterm_TaylorDiscreteLaplacian u z

/-- Four-direction second-difference quotient of the radial power. -/
def normPowerDiscreteLaplacian (k : ℝ) (t : ℝ) (x : ℂ) : ℝ :=
  (‖x + (t : ℂ)‖ ^ k + ‖x - (t : ℂ)‖ ^ k +
    ‖x + (t : ℂ) * Complex.I‖ ^ k + ‖x - (t : ℂ) * Complex.I‖ ^ k -
    4 * ‖x‖ ^ k) / t ^ 2

variable {H : ℂ → ℂ → ℂ → ℂ → ℂ} (k : ℂ) {a : ℝ} {f : ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
  {U : Set ℂ} {b : ℝ} {p : ℂ × ℂ × ℂ} {g : ℂ → ℂ} (dg : ℂ) (c : ℝ) (hg : AnalyticOnNhd ℂ g U)
  (A : ℂ) {u : ℂ} (B : ℂ) {z : ℂ} (n : ℕ) {t : ℝ} (hf : DifferentiableAt ℂ f z) (hu : u ≠ 1)
  (hz : z ∈ U)

theorem planarTaylorLinearCounterterm_add_TaylorDiscreteLaplacian (w : ℂ) :
    planarTaylorLinearCounterterm_TaylorDiscreteLaplacian u (z + w) =
      planarTaylorLinearCounterterm_TaylorDiscreteLaplacian u z + planarTaylorLinearCounterterm_TaylorDiscreteLaplacian u w := by
  simp only [planarTaylorLinearCounterterm_TaylorDiscreteLaplacian, add_div, star_add, Complex.add_re]
  ring

/-- Away from the fixed denominator singularity, the Taylor counterterms cancel from the
discrete Laplacian and leave the positive radial kernel. -/
theorem planarTaylorDiscreteQuotient_eq_kernel (k β : ℝ) :
    planarTaylorDiscreteQuotient k β t u =
      ‖u‖ ^ (-β) * normPowerDiscreteLaplacian k t (u - 1) := by
  have hcounter : planarTaylorLinearCounterterm_TaylorDiscreteLaplacian u (1 + (t : ℂ)) + planarTaylorLinearCounterterm_TaylorDiscreteLaplacian u (1 - (t : ℂ)) + planarTaylorLinearCounterterm_TaylorDiscreteLaplacian u (1 + (t : ℂ) * Complex.I) + planarTaylorLinearCounterterm_TaylorDiscreteLaplacian u (1 - (t : ℂ) * Complex.I) - 4 * planarTaylorLinearCounterterm_TaylorDiscreteLaplacian u 1 = 0 := by
      calc
        _ =  planarTaylorLinearCounterterm_TaylorDiscreteLaplacian u (1 + t) +
              planarTaylorLinearCounterterm_TaylorDiscreteLaplacian u (1 - t)  +
            (planarTaylorLinearCounterterm_TaylorDiscreteLaplacian u (1 + t * Complex.I) +
              planarTaylorLinearCounterterm_TaylorDiscreteLaplacian u (1 - t * Complex.I)) -
            4 * planarTaylorLinearCounterterm_TaylorDiscreteLaplacian u 1 := by ring
        _ = planarTaylorLinearCounterterm_TaylorDiscreteLaplacian u
              ((1 : ℂ) + t + (1 - t)) +
            planarTaylorLinearCounterterm_TaylorDiscreteLaplacian u
              ((1 : ℂ) + t * Complex.I + (1 - t * Complex.I)) -
            4 * planarTaylorLinearCounterterm_TaylorDiscreteLaplacian u 1 := by
              simp [← planarTaylorLinearCounterterm_add_TaylorDiscreteLaplacian]
        _ = planarTaylorLinearCounterterm_TaylorDiscreteLaplacian u 2 + planarTaylorLinearCounterterm_TaylorDiscreteLaplacian u 2 -
            4 * planarTaylorLinearCounterterm_TaylorDiscreteLaplacian u 1 := by ring_nf
        _ = 0 := by
          rw [show (2 : ℂ) = 1 + 1 by norm_num, planarTaylorLinearCounterterm_add_TaylorDiscreteLaplacian]
          ring
  have hR z : DOZZ.planarTaylorRemainder k β z u =
      planarTaylorNumerator k z u / ‖u‖ ^ β := by
    rfl
  rw [planarTaylorDiscreteQuotient, hR, hR, hR, hR, hR, show  planarTaylorNumerator .. / ‖u‖ ^ β +
        planarTaylorNumerator .. / ‖u‖ ^ β +
        planarTaylorNumerator .. / ‖u‖ ^ β +
        planarTaylorNumerator .. / ‖u‖ ^ β -
        4 * (planarTaylorNumerator .. / ‖u‖ ^ β)  =
      (planarTaylorNumerator .. +
        planarTaylorNumerator k (1 - (t : ℂ)) u +
        planarTaylorNumerator k (1 + (t : ℂ) * Complex.I) u +
        planarTaylorNumerator k (1 - (t : ℂ) * Complex.I) u -
        4 * planarTaylorNumerator k 1 u) / ‖u‖ ^ β by ring, show planarTaylorNumerator .. +
        planarTaylorNumerator .. +
        planarTaylorNumerator .. +
        planarTaylorNumerator .. -
        4 * planarTaylorNumerator .. =
         ‖u - (1 + (t : ℂ))‖ ^ k + ‖u - (1 - (t : ℂ))‖ ^ k +
          ‖u - (1 + (t : ℂ) * Complex.I)‖ ^ k +
          ‖u - (1 - (t : ℂ) * Complex.I)‖ ^ k - 4 * ‖u - 1‖ ^ k  by
      simp only [planarTaylorNumerator]
      grind, show u - (1 + (t : ℂ)) =  u - 1  - (t : ℂ) by ring, show u - (1 - (t : ℂ)) =  u - 1  + (t : ℂ) by ring, show u - (1 + (t : ℂ) * Complex.I) =
       u - 1  - (t : ℂ) * Complex.I by ring, show u - (1 - (t : ℂ) * Complex.I) =
       u - 1  + (t : ℂ) * Complex.I by ring, Real.rpow_neg (norm_nonneg u) β]
  simp only [normPowerDiscreteLaplacian]
  ring

include hu

/-- The pointwise limit of the corrected parent quotient is the positive Riesz kernel. -/
theorem planarTaylorDiscreteQuotient_tendsto (k β : ℝ) :
    Tendsto (fun t  => planarTaylorDiscreteQuotient k β t u)
      (𝓝[≠] 0)
      (𝓝 (k ^ 2 * (‖u‖ ^ (-β) * ‖u - 1‖ ^ (k - 2)))) := by
  have hlim := (tendsto_const_nhds.mul (norm_rpow_discrete_laplacian_tendsto k (u - 1) (sub_ne_zero.mpr hu))).congr' (show (fun t  => planarTaylorDiscreteQuotient ..) =ᶠ[𝓝[≠] (0 : ℝ)]
      fun t =>  ‖u‖ ^ (-β)  * normPowerDiscreteLaplacian .. by
      filter_upwards [] with t
      exact planarTaylorDiscreteQuotient_eq_kernel ..).symm
  grind

/-- A uniform Riesz-kernel majorant for the discrete quotients, away from the null collision. -/
theorem planarTaylorDiscreteQuotient_norm_le {k β : ℝ} (hk : 0 < k) (hβ : k < β) (hk₂ : β < 2) (ht : t ≠ 0) :
    ‖planarTaylorDiscreteQuotient k β t u‖ ≤
       2 * (2 * (k * (1 +  15 / 4  * ((1 - k / 2) *
        (1 / 4) ^ (k / 2 - 2)))) +
        2 * (3 ^ k + 2 ^ k) * 2 ^ (2 - k))  *
        (‖u‖ ^ (-β) * ‖u - 1‖ ^ (k - 2)) := by
  have hLap := norm_rpow_discrete_laplacian_le k hk (u - 1) (by linarith) (sub_ne_zero.mpr hu) ht
  have hw : 0 ≤ ‖u‖ ^ (-β) := Real.rpow_nonneg (norm_nonneg u) _
  rw [planarTaylorDiscreteQuotient_eq_kernel   .., Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
  exact (mul_le_mul_of_nonneg_left (by assumption) hw).trans_eq (by ring)

omit hu

/-- The Wirtinger derivative of a twice continuously real-differentiable function is
once continuously real-differentiable. -/
theorem differentiableAt_wirtingerZ_of_contDiffAt_two (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (fun w => wirtingerZ f w) z := ((show ContDiffAt ℝ 1
                                              _ z by fun_prop).div_const 2).differentiableAt (by norm_num)

/-- If the `∂z` derivative of a real-differentiable complex-valued function vanishes,
then its complex conjugate is complex-differentiable at that point. -/
theorem differentiableAt_star_of_wirtingerZ_eq_zero (hf : DifferentiableAt ℝ f z) (hzero : wirtingerZ f z = 0) :
    DifferentiableAt ℂ (fun w => star (f w)) z := by
  apply (differentiableAt_complex_iff_differentiableAt_real).2
  refine ⟨hf.star, ?_⟩
  have hzero' :
      (fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I) / 2 = 0 := by
    assumption
  have hrel : fderiv ℝ f z Complex.I = -Complex.I * fderiv ℝ f z 1 := by
    have hsub : fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I = 0 := by
      grind
    calc
      _ = -(Complex.I * Complex.I) *
          fderiv ℝ f z Complex.I := by simp
      _ = -Complex.I * (Complex.I * fderiv ℝ f z Complex.I) := by ring
      _ = _ := by grind
  rw [fderiv_star]
  simp_all

/-- The Wirtinger derivative is additive for differences of real-differentiable maps. -/
theorem wirtingerZ_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerZ (fun w => f w - g w) z = wirtingerZ f z - wirtingerZ g z := by
  have hneg := wirtingerZ_mul (differentiableAt_const (-1)) hg
  rw [show (fun w =>  -1  * g w) = fun w => -g w by simp] at hneg
  have hneg' : wirtingerZ (fun w => -g w) z = -wirtingerZ g z := by
    simpa [wirtingerZ] using hneg
  have hnegFun' : (fun w => -g w) = -g := by
    rfl
  have hadd := wirtingerZ_add hf hg.neg
  grind

include hf in
/-- On a complex-differentiable nonvanishing denominator, the `∂z` derivative of its
reciprocal is the ordinary reciprocal derivative. -/
theorem wirtingerZ_inv_of_differentiableAt (hzero : f z ≠ 0) :
    wirtingerZ (fun w => (f w)⁻¹) z = -(f z)⁻¹ ^ 2 * deriv f z := by
  have hInv : DifferentiableAt ℂ (fun w => (f w)⁻¹) z := hf.inv hzero
  rw [wirtingerZ_eq_deriv_of_differentiableAt hInv]
  exact rfl.trans ((hf.hasDerivAt.inv hzero).deriv.trans (by ring))

/-- The four entries of a Hermitian tensor are determined by the value, the two first Wirtinger
derivatives, and the mixed derivative at any point where the basis Wronskian is nonzero. -/
theorem hermitianTensor_coefficients_eq_of_wirtinger_jet {f g df C D : ℂ} (hW : f * dg - df * g ≠ 0) (h₀₀ : A * f * star f + B * f * star g +
      C * g * star f + D * g * star g = 0) (h₁₀ : A * df * star f + B * df * star g +
      C * dg * star f + D * dg * star g = 0) (h₀₁ : A * f * star df + B * f * star dg +
      C * g * star df + D * g * star dg = 0) (h₁₁ : A * df * star df + B * df * star dg +
      C * dg * star df + D * dg * star dg = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  have hR₂prod : (f * dg - df * g) * (C * star f + D * star g) = 0 := by
    grind
  have hS₂prod : (f * dg - df * g) * (C * star df + D * star dg) = 0 := by
    grind
  have hWstar  := star_ne_zero.mpr hW
  grind [star_sub, star_mul]

/-- For a Hermitian off-diagonal tensor, its value and first holomorphic Wirtinger derivative
already determine the two off-diagonal entries when the basis Wronskian is nonzero. -/
theorem hermitianOffDiagonal_eq_zero_of_value_and_z_derivative (f g df C : ℂ) (hW : f * dg - df * g ≠ 0) (hHerm : C = star B) (h₀ : B * f * star g + C * g * star f = 0) (h₁ : B * df * star g + C * dg * star f = 0) :
    B = 0 ∧ C = 0 := by
  have hBgProd : (f * dg - df * g) * (B * star g) = 0 := by
    grind
  aesop

/-- A constant-coefficient sesquilinear tensor in two holomorphic functions. -/
def hermitianQuadraticTensor (f g : ℂ → ℂ) (A B C D : ℂ) : ℂ → ℂ :=
  fun z => A * f z * star (f z) + B * f z * star (g z) +
    C * g z * star (f z) + D * g z * star (g z)

/-- The `∂z` expression of a constant sesquilinear tensor. -/
def hermitianQuadraticTensorZ (f g : ℂ → ℂ) (A B C D : ℂ) : ℂ → ℂ :=
  fun z => A * deriv f z * star (f z) + B * deriv f z * star (g z) +
    C * deriv g z * star (f z) + D * deriv g z * star (g z)

theorem function_add_apply (f g : ℂ → ℂ) :
    f + g = fun z => f z + g z := by
  rfl

include hf

theorem wirtingerZ_const_mul_star_term (hg : DifferentiableAt ℂ g z) :
    wirtingerZ (fun w => k * f w * star (g w)) z =
      k * deriv f z * star (g z) := by
  have hKf : DifferentiableAt ℂ (fun w => k * _) z :=
    (differentiableAt_const k).mul hf
  have h : wirtingerZ (fun w => (fun w => k * f w) w * star (g w)) z = star (g z) * deriv (fun w => k * f w) z := by
      rw [wirtingerZ_mul (hKf.restrictScalars ℝ)  (by fun_prop) ,
        wirtingerZ_star_eq_zero_of_differentiableAt hg,
        wirtingerZ_eq_deriv_of_differentiableAt hKf]
      simp
  grind [deriv_const_mul_field]

theorem wirtingerBar_const_mul_star_term (hg : DifferentiableAt ℂ g z) :
    wirtingerBar (fun w => k * f w * star (g w)) z =
      k * f z * star (deriv g z) := by
  have hKf : DifferentiableAt ℂ (fun w => k * _) z :=
    (differentiableAt_const k).mul hf
  rw [wirtingerBar_mul (hKf.restrictScalars ℝ)
 (by fun_prop) , wirtingerBar_eq_zero_of_differentiableAt hKf,
    show wirtingerBar .. = star _ by
      apply wirtingerBar_eq_star_deriv_of_star_differentiableAt hg
      simp]
  ring

theorem hermitianTensorTermDiffAt (hg : DifferentiableAt ℂ g z) :
    DifferentiableAt ℝ (fun w => k * f w * star (g w)) z := by
  fun_prop

omit hf

include hg hz

/-- First `∂z` derivative of the constant Hermitian tensor. -/
theorem hermitianQuadraticTensor_wirtingerZ (hf : AnalyticOnNhd ℂ f U) (C D : ℂ) :
    wirtingerZ (hermitianQuadraticTensor f g A B C D) z =
      hermitianQuadraticTensorZ f g A B C D z := by
  have hfAt := (hf z hz).differentiableAt
  have hgAt := (hg z hz).differentiableAt
  let t₁ : ℂ → ℂ := fun w => A * f w * star (f w)
  let t₂ : ℂ → ℂ := fun w => B * f w * star (g w)
  let t₃ : ℂ → ℂ := fun w => C * g w * star (f w)
  let t₄ : ℂ → ℂ := fun w => D * g w * star (g w)
  have hfun : hermitianQuadraticTensor f g A B C D =  t₁ + t₂  + (t₃ + t₄) := by
    funext w
    simp [hermitianQuadraticTensor, t₁, t₂, t₃, t₄]; ring
  have h₁ := hermitianTensorTermDiffAt (k := A) hfAt hfAt
  have h₂ := hermitianTensorTermDiffAt (k := B) hfAt hgAt
  have h₃ := hermitianTensorTermDiffAt (k := C) hgAt hfAt
  have h₄ := hermitianTensorTermDiffAt (k := D) hgAt hgAt
  have hsum₁ : wirtingerZ (t₁ + t₂) z = wirtingerZ t₁ z + wirtingerZ t₂ z := by
    grind [function_add_apply, wirtingerZ_add]
  have hsum₂ : wirtingerZ (t₃ + t₄) z = wirtingerZ t₃ z + wirtingerZ t₄ z := by
    grind [function_add_apply, wirtingerZ_add]
  calc
    _ = wirtingerZ t₁ z + wirtingerZ t₂ z +
          (wirtingerZ t₃ z + wirtingerZ t₄ z) := Eq.trans (by grind) ((show wirtingerZ ( t₁ + t₂  + (t₃ + t₄)) z =
wirtingerZ (t₁ + t₂) z + wirtingerZ (t₃ + t₄) z by
rw [function_add_apply]
apply wirtingerZ_add <;> fun_prop).trans (by grind))
    _ = _ := by
      rw [show t₁ = _ from rfl,
        show t₂ = _ from rfl,
        show t₃ = _ from rfl,
        show t₄ = _ from rfl, wirtingerZ_const_mul_star_term A hfAt hfAt,
        wirtingerZ_const_mul_star_term B hfAt hgAt,
        wirtingerZ_const_mul_star_term C hgAt hfAt,
        wirtingerZ_const_mul_star_term D hgAt hgAt]
      simp [hermitianQuadraticTensorZ]
      ring

/-- First `∂bar` derivative of the constant Hermitian tensor. -/
theorem hermitianQuadraticTensor_wirtingerBar (hf : AnalyticOnNhd ℂ f U) (C D : ℂ) :
    wirtingerBar (hermitianQuadraticTensor f g A B C D) z =
      A * f z * star (deriv f z) + B * f z * star (deriv g z) +
      C * g z * star (deriv f z) + D * g z * star (deriv g z) := by
  have hfAt := (hf z hz).differentiableAt
  have hgAt := (hg z hz).differentiableAt
  let t₁ : ℂ → ℂ := fun w => A * f w * star (f w)
  let t₂ : ℂ → ℂ := fun w => B * f w * star (g w)
  let t₃ : ℂ → ℂ := fun w => C * g w * star (f w)
  let t₄ : ℂ → ℂ := fun w => D * g w * star (g w)
  have hfun : hermitianQuadraticTensor f g A B C D =  t₁ + t₂  + (t₃ + t₄) := by
    funext w
    simp [hermitianQuadraticTensor, t₁, t₂, t₃, t₄]; ring
  have h₁ := hermitianTensorTermDiffAt (k := A) hfAt hfAt
  have h₂ := hermitianTensorTermDiffAt (k := B) hfAt hgAt
  have h₃ := hermitianTensorTermDiffAt (k := C) hgAt hfAt
  have h₄ := hermitianTensorTermDiffAt (k := D) hgAt hgAt
  have hsum₁ : wirtingerBar (t₁ + t₂) z = wirtingerBar t₁ z + wirtingerBar t₂ z := by
    grind [function_add_apply, wirtingerBar_add]
  have hsum₂ : wirtingerBar (t₃ + t₄) z = wirtingerBar t₃ z + wirtingerBar t₄ z := by
    grind [function_add_apply, wirtingerBar_add]
  calc
    _ = wirtingerBar t₁ z + wirtingerBar t₂ z +
          (wirtingerBar t₃ z + wirtingerBar t₄ z) := Eq.trans (by grind) ((show wirtingerBar ( t₁ + t₂  + (t₃ + t₄)) z =
wirtingerBar (t₁ + t₂) z + wirtingerBar (t₃ + t₄) z by
rw [function_add_apply]
apply wirtingerBar_add <;> fun_prop).trans (by grind))
    _ = _ := by
      grind [wirtingerBar_const_mul_star_term]

/-- A constant Hermitian tensor is twice continuously real-differentiable wherever its two
holomorphic factors are analytic. -/
theorem hermitianQuadraticTensor_contDiffAt_two (hf : AnalyticOnNhd ℂ f U) (C D : ℂ) :
    ContDiffAt ℝ 2 (hermitianQuadraticTensor f g A B C D) z := by
  have hfAt : ContDiffAt ℝ 2 f z := (hf z hz).contDiffAt.restrict_scalars ℝ
  have hgAt : ContDiffAt ℝ 2 g z := (hg z hz).contDiffAt.restrict_scalars ℝ
  have hstarF : ContDiffAt ℝ 2 (fun w => star (f w)) z := by
    rw [show (fun w => star _) = Complex.conjCLE ∘ f by
      rfl]
    fun_prop
  have hstarG : ContDiffAt ℝ 2 (fun w => star (g w)) z := by
    rw [show (fun w => star _) = Complex.conjCLE ∘ g by
      rfl]
    fun_prop
  change ContDiffAt ℝ 2
    (fun w => _ + _) z
  fun_prop

omit hg hz

/-- The first Gamma coefficient in the zero-to-one connection formula. -/
def gaussConnectionMinusGammaCoefficient₁ (p : ℂ × ℂ × ℂ) : ℂ :=
  Complex.Gamma p.2.2 * Complex.Gamma (p.2.2 - p.1 - p.2.1) *
    (Complex.Gamma (p.2.2 - p.1))⁻¹ * (Complex.Gamma (p.2.2 - p.2.1))⁻¹

/-- The second Gamma coefficient in the zero-to-one connection formula. -/
def gaussConnectionMinusGammaCoefficient₂ (p : ℂ × ℂ × ℂ) : ℂ :=
  Complex.Gamma p.2.2 * Complex.Gamma (p.1 + p.2.1 - p.2.2) *
    (Complex.Gamma p.1)⁻¹ * (Complex.Gamma p.2.1)⁻¹

/-- The first Gamma coefficient in the powered zero-to-one connection formula. -/
def gaussConnectionPlusGammaCoefficient₁ (p : ℂ × ℂ × ℂ) : ℂ :=
  Complex.Gamma (2 - p.2.2) * Complex.Gamma (p.2.2 - p.1 - p.2.1) *
    (Complex.Gamma (1 - p.1))⁻¹ * (Complex.Gamma (1 - p.2.1))⁻¹

/-- The second Gamma coefficient in the powered zero-to-one connection formula. -/
def gaussConnectionPlusGammaCoefficient₂ (p : ℂ × ℂ × ℂ) : ℂ :=
  Complex.Gamma (2 - p.2.2) * Complex.Gamma (p.1 + p.2.1 - p.2.2) *
    (Complex.Gamma (p.1 - p.2.2 + 1))⁻¹ *
      (Complex.Gamma (p.2.1 - p.2.2 + 1))⁻¹

include hH

/-- Every characterized family member tends to its normalized value `1` at the regular origin. -/
theorem gaussFamily_tendsto_one_at_zero (a b c : ℂ) (hc : ∀ n : ℕ, c ≠ -n) :
    Tendsto (H a b c) (𝓝 0) (𝓝 1) := by
  have hchar := hH a b c hc
  have hmem : (0 : ℂ) ∈ gaussSlitPlane := by simp [gaussSlitPlane]
  simpa [show H .. = 1 by simpa using hchar.2 0 (by norm_num)] using ((hchar.1 0 hmem).differentiableAt
                         (gaussSlitPlane_isOpen_for_basis.mem_nhds hmem)).continuousAt.tendsto

omit hH

/-- On the nondegenerate `K₂` locus, the coefficient ratio of [KRV, (Fundrelation)] solves the
undivided diagonal constraint. The proof retains the cases where a denominator Gamma is a pole: then
both the corresponding `K₁` factor and the totalized quotient vanish. -/
theorem gaussCoefficientRatio_mul_K₂_add_K₁_eq_zero (hK₂ : gaussK₂ a b c ≠ 0) :
    gaussCoefficientRatio a b c * gaussK₂ a b c + gaussK₁ a b c = 0 := by
  have hGamma₂c : Real.Gamma (2 - c) ≠ 0 := by
    intro h
    simp_all [gaussK₂]
  have hInv₁a : (Real.Gamma (1 - a))⁻¹ ≠ 0 := by
    intro h
    simp_all [gaussK₂]
  have hInv₁b : (Real.Gamma (1 - b))⁻¹ ≠ 0 := by
    intro h
    simp_all [gaussK₂]
  have hInvAc : (Real.Gamma (a - c + 1))⁻¹ ≠ 0 := by
    intro h
    simp_all [gaussK₂]
  have hInvBc : (Real.Gamma (b - c + 1))⁻¹ ≠ 0 := by
    intro h
    simp_all [gaussK₂]
  by_cases hd :  Real.Gamma (c - a) * Real.Gamma (c - b) *
         Real.Gamma a * Real.Gamma b  = 0
  · have hFactor : Real.Gamma (c - a) = 0 ∨ Real.Gamma (c - b) = 0 ∨
        Real.Gamma a = 0 ∨ Real.Gamma b = 0 := by
      grind
    have hK₁ : gaussK₁ a b c = 0 := by
      rcases hFactor with h | h | h | h <;>
        simp [gaussK₁, h]
    simp_all [gaussCoefficientRatio]
  · dsimp [gaussCoefficientRatio, gaussK₁, gaussK₂]
    grind

end DOZZ.Proofs
