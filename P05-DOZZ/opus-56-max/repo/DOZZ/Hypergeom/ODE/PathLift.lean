module

public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Hypergeom.Planar.DerivativeIntegrable
public import DOZZ.Hypergeom.Planar.RieszConvolution
public import DOZZ.Hypergeom.ODE.LiftUniqueness
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Topology.NhdsWithin
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Piecewise

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Polynomial Nat Complex
open scoped RightActions

namespace DOZZ.Proofs

theorem lFun_real_argument (x : ℝ) :
    DOZZ.lFun x =
      (Real.Gamma x / Real.Gamma (1 - x) : ℝ) := by
  change _ / _ = _
  rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by norm_cast, Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_div]

variable {k : ℝ} (a : ℂ) {f g : ℂ → ℂ} {β : ℝ} (b : ℂ) {z : ℂ} (hk : 0 < k) (c : ℂ) (n : ℕ)
  (hf : DifferentiableAt ℝ f z) (hβ : k < β) (hg : DifferentiableAt ℝ g z) (hβ₂ : β < 2)
  (hfg : f =ᶠ[𝓝 z] g)

include hk hβ hβ₂

/-- The Riesz convolution coefficient, after the mixed derivative, is the constant
`planarGaussConstant` (erratum K8, see docs/ERRATA-AND-DEVIATIONS.md). -/
theorem positive_riesz_coefficient_eq_planarGaussConstant :
    (
       (k / 2) ^ 2 / ((2 + k - β) / 2) ^ 2  * Real.pi *
        (Real.Gamma (1 - β / 2) * Real.Gamma (k / 2) *
          Real.Gamma ((β - k) / 2) /
            (Real.Gamma (β / 2) * Real.Gamma (1 - k / 2) *
              Real.Gamma (1 + (k - β) / 2)))
      : ℝ) =
      DOZZ.planarGaussConstant k β := by
  rw [DOZZ.planarGaussConstant, lFun_real_argument (β / 2), lFun_real_argument (-k / 2), lFun_real_argument (2 - β / 2 + k / 2)]
  norm_cast
  have hgNegB : Real.Gamma (1 - k / 2) =  -k / 2  * Real.Gamma (-k / 2) := by
    have h := Real.Gamma_add_one (by linarith : -k / 2 ≠ 0)
    grind
  have hgNegQ : Real.Gamma ((β - k) / 2) =
       -((2 + k - β) / 2)  * Real.Gamma (-((2 + k - β) / 2)) := by
    have h := Real.Gamma_add_one (by linarith : -((2 + k - β) / 2) ≠ 0)
    grind
  rw [show 1 - (2 - β / 2 + k / 2) = -((2 + k - β) / 2) by ring,
    show 1 + (k - β) / 2 = (2 + k - β) / 2 by ring,
    show 2 - β / 2 + k / 2 = 1 + (2 + k - β) / 2 by ring,
    show 1 - -k / 2 = 1 + k / 2 by ring,
    show Real.Gamma (1 + k / 2) =  k / 2  * Real.Gamma _ by
      rw [show 1 + k / 2 = k / 2 + 1 by ring]
      exact Real.Gamma_add_one (by positivity), show Real.Gamma (-k / 2) =
      Real.Gamma (1 - k / 2) / (-k / 2) by grind, show Real.Gamma (1 + (2 + k - β) / 2) =
       (2 + k - β) / 2  * Real.Gamma _ by
      rw [show 1 + (2 + k - β) / 2 = (2 + k - β) / 2 + 1 by ring]
      exact Real.Gamma_add_one (show 0 < (2 + k - β) / 2 by linarith).ne', show Real.Gamma (-((2 + k - β) / 2)) =
      Real.Gamma ((β - k) / 2) /  -((2 + k - β) / 2)  by grind]
  field_simp

/-- The mixed-kernel integral is the positive Riesz convolution, with its constant normalized to the
coefficient `planarGaussConstant` (erratum K8, see docs/ERRATA-AND-DEVIATIONS.md). -/
theorem planar_mixed_integral :
    ∀ z , z ≠ 0 → Integrable (DOZZ.planarMixedKernel k β z) volume ∧
      ( (k / 2) ^ 2 *  ∫ u : ℂ, DOZZ.planarMixedKernel k β z u   : ℝ) =
        (((2 + k - β) / 2) ^ 2 * ‖z‖ ^ (k - β) : ℝ) *
          DOZZ.planarGaussConstant k β := by
  intro z hz
  have hInt := positive_riesz_convolution_integrable hk hβ hβ₂ z hz
  have heq :  DOZZ.planarMixedKernel k β z  =ᵐ[volume]
       fun u => ‖u‖ ^ (-β) * ‖u - z‖ ^ (k - 2)  := by
    filter_upwards [Measure.ae_ne volume (0 : ℂ)] with u hu
    change _ ^ (k - 2) / _ = _
    grind [Real.rpow_neg]
  have hconv  := (integral_congr_ae heq).trans (positive_riesz_convolution_integral hk hβ hβ₂ z hz)
  let q  := (2 + k - β) / 2
  let C  := Real.pi * (Real.Gamma (1 - β / 2) * Real.Gamma (k / 2) *
    Real.Gamma ((β - k) / 2) /
      (Real.Gamma (β / 2) * Real.Gamma (1 - k / 2) *
        Real.Gamma (1 + (k - β) / 2)))
  let N  := ‖z‖ ^ (k - β)
  have hq : 0 < q := by grind
  have hC : ((k / 2) ^ 2 / q ^ 2 * C : ℝ) = DOZZ.planarGaussConstant k β := Eq.trans (by grind) (positive_riesz_coefficient_eq_planarGaussConstant hk hβ hβ₂)
  have halg : (k / 2) ^ 2 * C * N =  q ^ 2 * N  * ((k / 2) ^ 2 / q ^ 2 * C) := by
    field_simp
  refine ⟨by
      rw [integrable_congr heq]
      assumption, ?_⟩
  calc
    _ = Complex.ofReal ((k / 2) ^ 2 * C * N) := by
      grind
    _ = (q ^ 2 * N : ℝ) * ((k / 2) ^ 2 / q ^ 2 * C : ℝ) := by
      simp_all
    _ = _ := by grind

omit hk hβ hβ₂ in
theorem planarDifferenceKernel_rotate {ξ v : ℂ} (hξ : ‖ξ‖ = 1) :
    DOZZ.planarDifferenceKernel k β (ξ * z) (ξ * v) =
      DOZZ.planarDifferenceKernel k β z v := by
  rw [DOZZ.planarDifferenceKernel, DOZZ.planarDifferenceKernel, show ξ * v - ξ * z = ξ * (v - z) by ring]
  simp_all

theorem planarDifferenceKernel_integral_scale_norm :
    ∀ z ,
       ∫ u , DOZZ.planarDifferenceKernel k β z u  =
        ‖z‖ ^ (2 + k - β) *
           ∫ u , DOZZ.planarDifferenceKernel k β 1 u  := by
  intro z
  by_cases hz : z = 0
  · subst z
    rw [show DOZZ.planarDifferenceKernel k β 0 = fun _  => (0 : ℝ) by
        funext u
        simp [DOZZ.planarDifferenceKernel]]
    simp [(show 0 < 2 + k - β by linarith).ne']
  · let r  := ‖z‖
    let ξ  := z / r
    have hr : 0 < r := by positivity
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hξ : ‖ξ‖ = 1 := (by
dsimp [ξ]
rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
grind)
    let g (u : ℂ) := DOZZ.planarDifferenceKernel k β z (ξ * u)
    have hscaling :
         ∫ u , g (r • u)  = (r ^ 2)⁻¹ *  ∫ u , g u  := by
      have h := Measure.integral_comp_smul_of_nonneg volume g r (hR := hr.le)
      simp_all
    rw [show (fun u : ℂ => g _) = fun u =>
        r ^ (k - β) * DOZZ.planarDifferenceKernel k β 1 u by
        funext u
        exact (Eq.trans (by grind) (planarDifferenceKernel_rotate (k := k)  (z := r) hξ)).trans (show DOZZ.planarDifferenceKernel k β _ (r • u) = r ^ (k - β) * DOZZ.planarDifferenceKernel .. by
            by_cases hv : u = 0
            · subst u
              simp [DOZZ.planarDifferenceKernel, ne_of_gt (lt_trans hk hβ)]
            · have hnormv : ‖r • u‖ = r * ‖u‖ := by
                simp [abs_of_pos hr]
              have hshift : r • u - (r : ℂ) = (r : ℂ) * (u - 1) := by
                change (r : ℂ) * u - _ = _
                ring
              have hnormshift : ‖r • u - r‖ = r * ‖u - 1‖ := by
                simp_all
              have hpowerV : _ = _ * ‖u‖ ^ k :=
                Real.mul_rpow hr.le (norm_nonneg u)
              have hpowerShift : _ = _ * ‖u - 1‖ ^ k :=
                Real.mul_rpow hr.le (norm_nonneg _)
              change _ / _ =
                _ * (_ / _)
              grind [Real.mul_rpow, Real.rpow_sub]), integral_const_mul, show  ∫ u , g u  =
         ∫ u , DOZZ.planarDifferenceKernel ..  by
        change  ∫ u , DOZZ.planarDifferenceKernel ..  = _
        exact (LinearIsometryEquiv.measurePreserving _).integral_comp
                ((rotation ⟨ξ, by simpa [Submonoid.unitSphere] using hξ⟩).toContinuousLinearEquiv.toHomeomorph).measurableEmbedding
                _] at hscaling
    have hleft : r ^ 2 * (r ^ (k - β) *
         ∫ u , DOZZ.planarDifferenceKernel k β 1 u ) =
        r ^ (2 + k - β) *
           ∫ u , DOZZ.planarDifferenceKernel k β 1 u  := by
      have hp : r ^ 2 * r ^ (k - β) = r ^ (2 + (k - β)) := by
        rw [← Real.rpow_natCast ..]
        exact (Real.rpow_add hr ..).symm
      grind
    have hright : r ^ 2 * ((r ^ 2)⁻¹ *
         ∫ u , DOZZ.planarDifferenceKernel k β z u ) =
         ∫ u , DOZZ.planarDifferenceKernel k β z u  := by
      field_simp
    grind

omit hk hβ hβ₂

/-- The ordinary Gauss series has positive convergence radius whenever its denominator parameter
is not a nonpositive integer. -/
theorem ordinaryHypergeometricSeries_radius_pos (hc : ∀ n : ℕ, c ≠ -n) :
    0 < (ordinaryHypergeometricSeries ℂ a b c).radius := by
  by_cases ha : ∃ n : ℕ, a = -n
  · obtain ⟨n, hn⟩ := ha
    rw [show (ordinaryHypergeometricSeries ℂ a b c).radius = ⊤ by
        grind [ordinaryHypergeometric_radius_top_of_neg_nat₁]]
    simp
  · by_cases hb : ∃ n : ℕ, b = -n
    · obtain ⟨n, hn⟩ := hb
      rw [show (ordinaryHypergeometricSeries ℂ a b c).radius = ⊤ by
          grind [ordinaryHypergeometricSeries_symm, ordinaryHypergeometric_radius_top_of_neg_nat₁]]
      simp
    · rw [ordinaryHypergeometricSeries_radius_eq_one ℂ a b c fun n => ⟨(show ∀ n : ℕ, n ≠ -a by grind) n, (show ∀ n : ℕ, n ≠ -b by grind) n, (show ∀ n : ℕ, n ≠ -c by grind) n⟩]
      norm_num

/-- The ordinary Gauss power series converges throughout the open unit disk whenever its
denominator parameter is not a nonpositive integer. Terminating numerator parameters have
infinite radius; otherwise the radius is exactly one. -/
theorem ordinaryHypergeometricSeries_one_le_radius (hc : ∀ n : ℕ, c ≠ -n) :
    1 ≤ (ordinaryHypergeometricSeries ℂ a b c).radius := by
  by_cases ha : ∃ n : ℕ, a = -n
  · obtain ⟨n, hn⟩ := ha
    rw [show (ordinaryHypergeometricSeries ℂ a b c).radius = ⊤ by
        grind [ordinaryHypergeometric_radius_top_of_neg_nat₁]]
    simp
  · by_cases hb : ∃ n : ℕ, b = -n
    · obtain ⟨n, hn⟩ := hb
      rw [show (ordinaryHypergeometricSeries ℂ a b c).radius = ⊤ by
          grind [ordinaryHypergeometricSeries_symm, ordinaryHypergeometric_radius_top_of_neg_nat₁]]
      simp
    · rw [ordinaryHypergeometricSeries_radius_eq_one ℂ a b c
        fun n => ⟨(show ∀ n : ℕ, n ≠ -a by grind) n, (show ∀ n : ℕ, n ≠ -b by grind) n, (show ∀ n : ℕ, n ≠ -c by grind) n⟩]

/-- The principal Gauss cut plane is an open subset of the regular plane. -/
theorem gaussCutPlane_isOpen : IsOpen gaussCutPlane := (isOpen_compl_singleton.preimage Complex.continuous_im).union
                                                    (isOpen_Ioo.preimage Complex.continuous_re)

/-- Every point of the principal cut plane avoids the two singularities of the Gauss system. -/
theorem gaussCutPlane_subset_regularPlane : gaussCutPlane ⊆ gaussRegularPlane := by
  intro z hz
  rcases hz with him | ⟨hz0, hz1⟩
  · constructor
    · intro h
      apply him
      rw [h]
      simp
    · intro h
      apply him
      rw [h]
      simp
  · constructor
    · intro h
      simp_all
    · intro h
      simp_all

/-- The principal Gauss cut plane is star-convex about its midpoint. -/
theorem gaussCutPlane_starConvex :
    StarConvex ℝ (1 / 2) gaussCutPlane := by
  intro z hz s t hs ht hst
  change _ ∨ _ at hz
  change (_ + t • z).im ≠ 0 ∨
     0 < (_ + t • z).re ∧
      (_ + t • z).re < 1 
  rcases hz with him | ⟨hz0, hz1⟩
  · by_cases ht0 : t = 0
    · right
      rw [ht0, show s = 1 by linarith]
      norm_num
    simp_all
  · right
    rw [show (s • (1 / 2 : ℂ) + t • z).re = s / 2 + t * z.re by
        simp
        ring]
    constructor
    · nlinarith
    nlinarith

/-- Contractibility of the principal Gauss cut plane as a subtype. -/
instance gaussCutPlane_contractible : ContractibleSpace gaussCutPlane := by
  apply gaussCutPlane_starConvex.contractibleSpace
  exact ⟨(1 / 2 : ℂ), by norm_num [gaussCutPlane]⟩

theorem gaussRegularPlane_isOpen : IsOpen gaussRegularPlane := isOpen_ne.inter isOpen_ne

theorem ordinaryHypergeometric_pochhammer_denominator_ne_zero (hc : ∀ k : ℕ, c ≠ -k) :
    Polynomial.eval c (ascPochhammer ℂ n) ≠ 0 := by
  intro h
  obtain ⟨k, hkn, hkc⟩ := (ascPochhammer_eval_eq_zero_iff ..).mp h
  grind

/-- Multiplying successive ordinary-series coefficients by their denominator factors gives the
three-term recurrence for the Gauss equation. -/
theorem ordinaryHypergeometricCoefficient_gauss_recurrence (hc : ∀ k : ℕ, c ≠ -k) :
     (n + 1) * (n + c)  * ordinaryHypergeometricCoefficient a b c (n + 1) =
      (n + a) * (n + b) * ordinaryHypergeometricCoefficient a b c n := by
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval]
  rw [show (n + 1).factorial = (n + 1 : ℂ) * (n.factorial : ℂ) by exact_mod_cast Nat.factorial_succ n]
  field_simp [ordinaryHypergeometric_pochhammer_denominator_ne_zero _ n hc, show c + n ≠ 0 by grind, show (n.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero n]
  ring

include hf hg

/-- The Wirtinger derivative obeys the ordinary product rule for real-differentiable
complex-valued functions. -/
theorem wirtingerZ_mul :
    wirtingerZ (fun w => f w * g w) z =
      f z * wirtingerZ g z + g z * wirtingerZ f z := by
  rw [wirtingerZ, wirtingerZ, wirtingerZ, fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply]
  ring

/-- The Wirtinger derivative is additive on functions differentiable at the point. -/
theorem wirtingerZ_add :
    wirtingerZ (fun w => f w + g w) z = wirtingerZ f z + wirtingerZ g z := by
  have hfd : fderiv ℝ (fun w => _ + _) z = fderiv ℝ f z + fderiv ℝ g z := fderiv_add hf hg
  grind [wirtingerZ]

omit hf hg

/-- On a complex-differentiable function, the Wirtinger derivative is the ordinary complex
derivative. -/
theorem wirtingerZ_eq_deriv_of_differentiableAt (hf : DifferentiableAt ℂ f z) :
    wirtingerZ f z = deriv f z := by
  have hfR  := hf.restrictScalars ℝ
  have hCR := (differentiableAt_complex_iff_differentiableAt_real.mp hf).2
  have hI : fderiv ℝ f z Complex.I = Complex.I * fderiv ℝ f z 1 := by
    assumption
  simp [wirtingerZ, hI, complexOfReal_deriv hfR hCR, ← mul_assoc]

/-- The Wirtinger derivative annihilates the conjugate of a holomorphic function. -/
theorem wirtingerZ_star_eq_zero_of_differentiableAt (hf : DifferentiableAt ℂ f z) :
    wirtingerZ (fun w => star (f w)) z = 0 := by
  have hCR := (differentiableAt_complex_iff_differentiableAt_real.mp hf).2
  rw [wirtingerZ, fderiv_star]
  simp only [ContinuousLinearMap.comp_apply]
  change (star (fderiv ℝ f z 1) -
      Complex.I * star (fderiv ℝ f z Complex.I)) / 2 = 0
  rw [show fderiv ℝ f z Complex.I = Complex.I * fderiv ℝ f z 1 by assumption, star_mul]
  simp only [Complex.star_def, Complex.conj_I]
  ring_nf
  simp

include hf hg hfg in
/-- The Wirtinger derivative is unchanged when two functions agree near the evaluation point. -/
theorem wirtingerZ_congr_of_eventuallyEq :
    wirtingerZ f z = wirtingerZ g z := by
  rw [wirtingerZ, wirtingerZ, show fderiv ℝ f z = fderiv ℝ g z by
      exact (hfg.hasFDerivAt_iff.mp hf.hasFDerivAt).unique hg.hasFDerivAt]

/-- The conjugate Wirtinger derivative, defined by conjugating the `∂z` operator. -/
def wirtingerBar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  star (wirtingerZ (fun w => star (f w)) z)

include hf hg

/-- The conjugate Wirtinger derivative obeys the product rule for real-differentiable maps. -/
theorem wirtingerBar_mul :
    wirtingerBar (fun w => f w * g w) z =
      f z * wirtingerBar g z + g z * wirtingerBar f z := by
  have hfstar : DifferentiableAt ℝ (fun w => star (f w)) z := by
    fun_prop
  have hgstar : DifferentiableAt ℝ (fun w => star (g w)) z := by
    fun_prop
  have hmul := wirtingerZ_mul hfstar hgstar
  unfold wirtingerBar
  simp_all

/-- The conjugate Wirtinger derivative is additive on real-differentiable maps. -/
theorem wirtingerBar_add :
    wirtingerBar (fun w => f w + g w) z = wirtingerBar f z + wirtingerBar g z := by
  unfold wirtingerBar
  rw [show (fun w => star _) =
       fun w => star (f w) + star (g w)  by simp, wirtingerZ_add (by
      exact (Complex.differentiable_conj.differentiableAt ).comp z hf) (by
      exact Complex.differentiable_conj.differentiableAt.comp z hg)]
  simp

include hfg

/-- The conjugate Wirtinger derivative is unchanged by local equality of differentiable maps. -/
theorem wirtingerBar_congr_of_eventuallyEq : wirtingerBar f z = wirtingerBar g z := by
  have hstar : (fun w => star (f w)) =ᶠ[𝓝 z]  fun w => star (g w)  := by
    filter_upwards [hfg] with w hw
    grind
  have h := wirtingerZ_congr_of_eventuallyEq (by
      exact (Complex.differentiable_conj.differentiableAt ).comp z hf) (by
      exact Complex.differentiable_conj.differentiableAt.comp z hg) hstar
  unfold wirtingerBar
  grind

omit hf hg hfg

/-- The conjugate Wirtinger derivative annihilates a holomorphic function. -/
theorem wirtingerBar_eq_zero_of_differentiableAt (hf : DifferentiableAt ℂ f z) : wirtingerBar f z = 0 := by
  grind [wirtingerBar, wirtingerZ_star_eq_zero_of_differentiableAt]

/-- If the conjugate of a real-differentiable map is holomorphic, its conjugate Wirtinger
derivative is the conjugate of the ordinary derivative of that holomorphic map. -/
theorem wirtingerBar_eq_star_deriv_of_star_differentiableAt {h : ℂ → ℂ} (hh : DifferentiableAt ℂ h z) (hfun : (fun w => star (f w)) = h) :
    wirtingerBar f z = star (deriv h z) := by
  unfold wirtingerBar
  grind [wirtingerZ_eq_deriv_of_differentiableAt]

end DOZZ.Proofs

section

open Set

namespace DOZZ.Proofs

end DOZZ.Proofs

end

section

open Set

namespace DOZZ.Proofs

end DOZZ.Proofs

end
