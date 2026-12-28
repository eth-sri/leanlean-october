module

public import DOZZ.Hypergeom.ODE.LiftUniqueness
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Hypergeom.ODE.PathLift
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public noncomputable section

open MeasureTheory Polynomial FormalMultilinearSeries Filter Set Topology

namespace DOZZ.Proofs

variable {k : ℝ} {U : Set ℂ} {H : ℂ → ℂ → ℂ → ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {β : ℝ}
  (hU : IsOpen U) (hH : IsGaussHypergeometricFamily H) (a : ℂ) (hk : 0 < k)
  {q : FormalMultilinearSeries ℂ ℂ ℂ} {f : ℂ → ℂ} (b : ℂ) (hβ : k < β)
  (hf : AnalyticOnNhd ℂ (fun w => star (f w)) U) (c : ℂ) {z : ℂ} (n : ℕ) (hz : z ∈ U)

include hk hβ

theorem planarTaylorRemainder_rotate {ξ v : ℂ} (hξ : ‖ξ‖ = 1) :
    DOZZ.planarTaylorRemainder k β (ξ * z) (ξ * v) =
      DOZZ.planarTaylorRemainder k β z v := by
  by_cases hv : v = 0
  · subst v
    simp [DOZZ.planarTaylorRemainder, ne_of_gt (lt_trans hk hβ)]
  · have hξ0 : ξ ≠ 0 := by
      intro h
      simp [h] at hξ
    have hshift : ξ * v - ξ * z = ξ * (v - z) := by ring
    have hquot :  ξ * z  / (ξ * v) = z / v := by
      field_simp
    rw [DOZZ.planarTaylorRemainder, DOZZ.planarTaylorRemainder,
      show ‖ξ * v - ξ * z‖ = ‖v - z‖ by simp_all, show ‖ξ * v‖ = ‖v‖ by simp_all, hquot, show star _ / star _ = star z / star v by
        simpa using  congrArg star hquot ]

/-- The parent Taylor integral is homogeneous of degree `2 + k - β`, including at the zero
center. -/
theorem planarTaylorRemainder_integral_scale_norm (hβ₂ : β < 2) :
    ∀ z ,
       ∫ u , DOZZ.planarTaylorRemainder k β z u  =
        ‖z‖ ^ (2 + k - β) *
           ∫ u , DOZZ.planarTaylorRemainder k β 1 u  := by
  intro z
  have hα : 0 < 2 + k - β := by linarith
  by_cases hz : z = 0
  · subst z
    simp [show DOZZ.planarTaylorRemainder k β 0 = fun _ : ℂ => (0 : ℝ) by
        funext u
        simp [DOZZ.planarTaylorRemainder], hα.ne']
  · let r  := ‖z‖
    let ξ  := z / (r : ℂ)
    have hr : 0 < r := by positivity
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hξ : ‖ξ‖ = 1 := by
      dsimp [ξ]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      grind
    have hscale :  ∫ u : ℂ, DOZZ.planarTaylorRemainder k β z u  = r ^ (2 + k - β) *  ∫ u : ℂ, DOZZ.planarTaylorRemainder k β 1 u  := by
        let g (u : ℂ) := DOZZ.planarTaylorRemainder k β z (ξ * u)
        have hscaling :
             ∫ u , g (r • u)  = (r ^ 2)⁻¹ *  ∫ u , g u  := by
          have h := Measure.integral_comp_smul_of_nonneg volume g r (hR := hr.le)
          simp_all
        rw [show (fun u : ℂ => g _) = fun u =>
            r ^ (k - β) * DOZZ.planarTaylorRemainder k β 1 u by
            funext u
            exact (Eq.trans (by grind) (planarTaylorRemainder_rotate  hk hβ hξ)).trans (show DOZZ.planarTaylorRemainder k β (r : ℂ) (r • u) = r ^ (k - β) * DOZZ.planarTaylorRemainder .. by
                by_cases hv : u = 0
                · subst u
                  simp [DOZZ.planarTaylorRemainder, ne_of_gt (lt_trans hk hβ)]
                · have hnormv : ‖r • u‖ = r * ‖u‖ := by
                    simp [abs_of_pos hr]
                  have hshift : r • u - (r : ℂ) = (r : ℂ) * (u - 1) := by
                    change (r : ℂ) * u - _ = _
                    ring
                  have hnormshift : ‖r • u - r‖ = r * ‖u - 1‖ := by
                    simp_all
                  have hrC : (r : ℂ) ≠ 0 := by assumption
                  have hquot : (r : ℂ) /  r • u  = 1 / u := by
                    grind
                  have hstarquot : star (r : ℂ) / star (r • u) = star 1 / star u := by
                    simpa using  congrArg star hquot 
                  change (_ +
                       k / 2  * _ *
                        _) /
                      _ =
                    _ *
                      ((_ +  k / 2  * _ *
                        _) / _)
                  grind [Real.mul_rpow, Real.rpow_sub]), integral_const_mul, show  ∫ u , g u  =
             ∫ u , DOZZ.planarTaylorRemainder ..  by
            change  ∫ u , DOZZ.planarTaylorRemainder ..  = _
            let c : Circle := ⟨ξ, by simpa [Submonoid.unitSphere] using hξ⟩
            exact (LinearIsometryEquiv.measurePreserving _).integral_comp
                    ((rotation c).toContinuousLinearEquiv.toHomeomorph).measurableEmbedding
                    _] at hscaling
        have hleft : r ^ 2 * (r ^ (k - β) *
             ∫ u , DOZZ.planarTaylorRemainder k β 1 u ) =
            r ^ (2 + k - β) *
               ∫ u , DOZZ.planarTaylorRemainder k β 1 u  := by
          have hp : r ^ 2 * r ^ (k - β) = r ^ (2 + (k - β)) := by
            rw [← Real.rpow_natCast ..]
            exact (Real.rpow_add hr ..).symm
          grind
        simp_all
    assumption

omit hk hβ

theorem gaussCutPlane_subset_gaussSlitPlane :
    gaussCutPlane ⊆ gaussSlitPlane := by
  intro z hz
  change _ ∨ _
  change _ ∨ _ at hz
  grind

theorem gaussCutPlane_subset_Complex_slitPlane :
    gaussCutPlane ⊆ Complex.slitPlane := by
  intro z hz
  rw [Complex.mem_slitPlane_iff]
  change _ ∨ _ at hz
  grind

theorem one_sub_gaussCutPlane_subset_gaussSlitPlane :
    (fun z  => 1 - z) ⁻¹' gaussSlitPlane ⊇ gaussCutPlane := by
  intro z hz
  change (1 - z).im ≠ 0 ∨ (1 - z).re < 1
  change _ ∨ _ at hz
  aesop

/-- Reflection across `1/2` preserves the common Gauss cut plane. -/
theorem one_sub_gaussCutPlane_subset_gaussCutPlane :
    (fun z  => 1 - z) ⁻¹' gaussCutPlane ⊇ gaussCutPlane := by
  intro z hz
  rcases hz with him | ⟨hpos, hlt⟩
  · left
    simp_all
  · right
    simp_all

theorem two_sub_parameter_ne_nat_neg (hc : ∀ n : ℤ, c ≠ n) : ∀ n : ℕ, 2 - c ≠ -n := by
  intro n heq
  apply hc (n + 2)
  exact_mod_cast  by grind

theorem one_add_a_add_b_sub_c_ne_nat_neg (hδ : ∀ n : ℤ, c - a - b ≠ n) :
    ∀ n : ℕ, 1 + a + b - c ≠ -n := by
  intro n heq
  apply hδ (n + 1)
  exact_mod_cast  by grind

include hH

/-- The first local solution at zero inherits holomorphy from the defining family. -/
theorem gaussFMinus_differentiableOn_cutPlane (hc : ∀ n : ℤ, c ≠ n) :
    DifferentiableOn ℂ (gaussFMinus H a b c) gaussCutPlane := ((hH a b c (by
      intro n heq
      apply hc (-n)
      exact heq.trans (by simp))).1).mono
                                                          gaussCutPlane_subset_gaussSlitPlane

/-- The powered second local solution at zero is holomorphic on the common cut plane. -/
theorem gaussFPlus_differentiableOn_cutPlane (hc : ∀ n : ℤ, c ≠ n) :
    DifferentiableOn ℂ (gaussFPlus H a b c) gaussCutPlane := by
  have hpow : DifferentiableOn ℂ (fun z : ℂ => z ^ (1 - c)) gaussCutPlane :=
    differentiableOn_id.cpow_const fun z hz => gaussCutPlane_subset_Complex_slitPlane hz
  have htransOn  :=
    (hH (a - c + 1) (b - c + 1) _
(two_sub_parameter_ne_nat_neg _ hc)).1.mono gaussCutPlane_subset_gaussSlitPlane
  change DifferentiableOn ℂ
    (fun z : ℂ => _ * H _ _ (2 - c) z) gaussCutPlane
  fun_prop

/-- The powered second local solution at one is holomorphic on the common cut plane. -/
theorem gaussGPlus_differentiableOn_cutPlane (hδ : ∀ n : ℤ, c - a - b ≠ n) :
    DifferentiableOn ℂ (gaussGPlus H a b c) gaussCutPlane := by
  have harg : DifferentiableOn ℂ (fun z  => 1 - z) gaussCutPlane := by
    fun_prop
  exact (harg.cpow_const (by
      intro z hz
      rw [Complex.mem_slitPlane_iff]
      rcases hz with him | ⟨hpos, hlt⟩
      · simp_all
      simp_all)).mul ((hH _ _ _
                                                                  (by
      intro n heq
      apply hδ (-(n + 1))
      have hcast : c - a - b = -(n + 1) := by
        grind
      exact_mod_cast hcast)).1.comp harg one_sub_gaussCutPlane_subset_gaussSlitPlane)

omit hH

/-- The ordinary Gauss power series, viewed as a formal multilinear series. -/
def gaussSeriesAtZero (a b c : ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  ordinaryHypergeometricSeries ℂ a b c

/-- The scalar power series for the derivative of the ordinary Gauss series. -/
def gaussFirstDerivativeSeries (a b c : ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).compFormalMultilinearSeries
    (gaussSeriesAtZero a b c).derivSeries

/-- The power series for `z` times the derivative of the ordinary Gauss series. -/
def gaussZFirstDerivativeSeries (a b c : ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  (gaussSeriesAtZero a b c).derivSeries.unshift 0

/-- The series for `(1-z)` times the derivative, formed by subtraction. -/
def gaussOneSubZDerivativeSeries (a b c : ℂ) :
    FormalMultilinearSeries ℂ ℂ ℂ :=
  gaussFirstDerivativeSeries a b c - gaussZFirstDerivativeSeries a b c

/-- The power series for `z` times the derivative of `(1-z)f'`. -/
def gaussZOneSubZDerivativeDerivativeSeries (a b c : ℂ) :
    FormalMultilinearSeries ℂ ℂ ℂ :=
  (gaussOneSubZDerivativeSeries a b c).derivSeries.unshift 0

/-- Formal series for the Gauss differential residual written using the Euler derivative. -/
def gaussEquationResidualSeries (a b c : ℂ) :
    FormalMultilinearSeries ℂ ℂ ℂ :=
  gaussZOneSubZDerivativeDerivativeSeries a b c -
    (a + b) • gaussZFirstDerivativeSeries a b c +
    c • gaussFirstDerivativeSeries a b c -
    (a * b) • gaussSeriesAtZero a b c

theorem gaussSeriesCoeff_eq :
    (gaussSeriesAtZero a b c).coeff n = ordinaryHypergeometricCoefficient a b c n := by
  change ordinaryHypergeometricSeries ℂ a b c n (fun _ => (1 : ℂ)) = _
  rw [ordinaryHypergeometricSeries_apply_eq]
  simp

theorem gaussFirstDerivativeSeries_coeff :
    (gaussFirstDerivativeSeries a b c).coeff n =
      (n + 1) * ordinaryHypergeometricCoefficient a b c (n + 1) := by
  change ((gaussSeriesAtZero a b c).derivSeries.coeff n) 1 = _
  grind [FormalMultilinearSeries.derivSeries_coeff_one, gaussSeriesCoeff_eq]

theorem gaussZFirstDerivativeSeries_coeff_zero :
    (gaussZFirstDerivativeSeries a b c).coeff 0 = 0 := by
  rfl

theorem gaussZFirstDerivativeSeries_coeff :
    (gaussZFirstDerivativeSeries a b c).coeff n =
      n * ordinaryHypergeometricCoefficient a b c n := by
  cases n with
  | zero => simp [gaussZFirstDerivativeSeries_coeff_zero]
  | succ n => exact (by
            change ((gaussSeriesAtZero a b c).derivSeries.coeff n) 1 = _
            grind [FormalMultilinearSeries.derivSeries_coeff_one, gaussSeriesCoeff_eq])

theorem gaussOneSubZDerivativeSeries_coeff :
    (gaussOneSubZDerivativeSeries a b c).coeff n =
       (n + 1) * ordinaryHypergeometricCoefficient a b c (n + 1) -
        n * ordinaryHypergeometricCoefficient a b c n  := by
  change (gaussFirstDerivativeSeries a b c).coeff n -
    (gaussZFirstDerivativeSeries a b c).coeff n = _
  rw [gaussFirstDerivativeSeries_coeff, gaussZFirstDerivativeSeries_coeff]

theorem gaussZOneSubZDerivativeDerivativeSeries_coeff :
  (gaussZOneSubZDerivativeDerivativeSeries a b c).coeff n =
      n * (gaussOneSubZDerivativeSeries a b c).coeff n := by
  cases n with
  | zero =>
      simp
      rfl
  | succ n =>
      change ((gaussOneSubZDerivativeSeries a b c).derivSeries.coeff n) 1 = _
      simp

theorem gaussSeriesCoeff_add' :
    (p + q).coeff n = p.coeff n + q.coeff n := rfl

theorem gaussSeriesCoeff_sub' :
    (p - q).coeff n = p.coeff n - q.coeff n := rfl

theorem gaussSeriesCoeff_smul' (x : ℂ) : (x • p).coeff n = x • p.coeff n := rfl

theorem gaussEquationResidualSeries_coeff :
    (gaussEquationResidualSeries a b c).coeff n =
       (n + 1) * (n + c) * ordinaryHypergeometricCoefficient a b c (n + 1) -
        (n + a) * (n + b) * ordinaryHypergeometricCoefficient a b c n  := by
  rw [gaussEquationResidualSeries, gaussSeriesCoeff_sub', gaussSeriesCoeff_add',
    gaussSeriesCoeff_sub', gaussSeriesCoeff_smul', gaussSeriesCoeff_smul',
    gaussSeriesCoeff_smul', gaussZOneSubZDerivativeDerivativeSeries_coeff,
    gaussOneSubZDerivativeSeries_coeff, gaussZFirstDerivativeSeries_coeff,
    gaussFirstDerivativeSeries_coeff, gaussSeriesCoeff_eq]
  ring

theorem hasFPowerSeriesOnBall_ordinaryHypergeometric (hc : ∀ n : ℕ, c ≠ -n) :
    HasFPowerSeriesOnBall (ordinaryHypergeometric a b c)
      (gaussSeriesAtZero a b c) 0 1 := by
  let p := gaussSeriesAtZero a b c
  rw [show ordinaryHypergeometric a b c = p.sum by rfl]
  exact p.hasFPowerSeriesOnBall (ordinaryHypergeometricSeries_radius_pos a b c hc) |>.mono (by norm_num) (ordinaryHypergeometricSeries_one_le_radius a b c hc)

/-- On the open unit disk, the ordinary series solves the scalar Gauss equation. This is
the origin seed for the first-order continuation system; it includes terminating numerator cases. -/
theorem ordinaryHypergeometric_gaussEquation_on_unitDisk (hc : ∀ n : ℕ, c ≠ -n) :
    ∀ z , ‖z‖ < 1 →
      gaussHolomorphicOperator a b c (ordinaryHypergeometric a b c) z = 0 := by
  let f : ℂ → ℂ := ordinaryHypergeometric a b c
  let g (z : ℂ) := deriv f z - z * deriv f z
  have hf := hasFPowerSeriesOnBall_ordinaryHypergeometric a b c hc
  let evalOne : (ℂ →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ 1
  have hfprimeComp := evalOne.comp_hasFPowerSeriesOnBall hf.fderiv
  have hfprime : HasFPowerSeriesOnBall (deriv f)
      (evalOne.compFormalMultilinearSeries (gaussSeriesAtZero a b c).derivSeries) 0 1 := by
    assumption
  have hzf : HasFPowerSeriesOnBall (fun z => z * deriv f z)
      (gaussZFirstDerivativeSeries a b c) 0 1 := by
    have h := hf.fderiv.unshift (z := (0 : ℂ))
    aesop
  intro z hz
  have hzball : z ∈ Metric.eball (0 : ℂ) 1 := by
    simpa [enorm_eq_nnnorm] using
      (ENNReal.coe_lt_coe.mpr (by assumption))
  have hsum := (show HasFPowerSeriesOnBall
      (fun z => z * deriv g z - (a + b) • (z * deriv f z) +
        c • deriv f z - (a * b) • f z)
      (gaussEquationResidualSeries a b c) .. by
      convert ((show HasFPowerSeriesOnBall (fun z =>
        z * deriv g z) _ .. by
          have h := (hfprime.sub hzf).fderiv |>.unshift (z := (0 : ℂ))
          aesop).sub (hzf.const_smul (c := a + b))).add
          (hfprime.const_smul (c := c)) |>.sub (hf.const_smul (c := a * b)) using 1
      rfl).sum hzball
  rw [show gaussEquationResidualSeries a b c = 0 by
      apply FormalMultilinearSeries.ext
      intro n
      apply FormalMultilinearSeries.coeff_eq_zero.mp
      rw [gaussEquationResidualSeries_coeff]
      exact sub_eq_zero.mpr (ordinaryHypergeometricCoefficient_gauss_recurrence a b c n hc)] at hsum
  have hres : z * deriv g z - (a + b) • (z * deriv f z) +
      c • deriv f z - (a * b) • f z = 0 := by
    simpa [FormalMultilinearSeries.sum] using hsum
  have hfprimeDiff  :=
    (hfprime.analyticAt_of_mem hzball).differentiableAt
  rw [show gaussHolomorphicOperator .. =
      z * deriv g z - (a + b) * (z * deriv f z) +
        c * deriv f z - (a * b) * f z by
      rw [show deriv .. =
      deriv (deriv f) z - (deriv f z + z * deriv (deriv f) z) by
          change deriv (_ - fun w => w * deriv f w) z = _
          simp_all]
      simp only [gaussHolomorphicOperator]
      ring]
  assumption

include hH in
/-- A family characterized by its ordinary-series germ solves the Gauss equation on the common
principal cut plane. The local series equation is extended by analytic uniqueness. -/
theorem gauss_family_holomorphicOperator_eq_zero (hc : ∀ n : ℕ, c ≠ -n) :
    ∀ z ∈ gaussCutPlane, gaussHolomorphicOperator a b c (H a b c) z = 0 := by
  let f  := H a b c
  let g : ℂ → ℂ := ordinaryHypergeometric a b c
  have hchar  := hH a b c hc
  have hresAnalytic : AnalyticOnNhd ℂ
      (fun z => gaussHolomorphicOperator a b c f z) gaussCutPlane := by
    intro z hz
    have hfz := hchar.1.analyticOnNhd ((isOpen_compl_singleton.preimage Complex.continuous_im).union
                                  (isOpen_Iio.preimage Complex.continuous_re)) z (gaussCutPlane_subset_gaussSlitPlane hz)
    dsimp [gaussHolomorphicOperator]
    fun_prop
  have hEq : (Metric.ball (0 : ℂ) 1).EqOn f g := fun z hz => hchar.2 z (by simp_all)
  have hEq'  :=
    hEq.deriv Metric.isOpen_ball
  have hresZeroDisk : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      gaussHolomorphicOperator a b c f z = 0 := by
    intro z hz
    have h := ordinaryHypergeometric_gaussEquation_on_unitDisk a b c hc z ?_
    · simpa [gaussHolomorphicOperator, hEq hz, hEq' hz, (hEq'.deriv Metric.isOpen_ball : (Metric.ball (0 : ℂ) 1).EqOn (deriv (deriv f)) (deriv (deriv g))) hz] using h
    simp_all
  have hcutBase : (1 / 2 : ℂ) ∈ gaussCutPlane := by norm_num [gaussCutPlane]
  have hzeroNear : (gaussHolomorphicOperator a b c f) =ᶠ[𝓝 (1 / 2 : ℂ)]
      (fun _ => (0 : ℂ)) := by
    filter_upwards [Metric.ball_mem_nhds _ (by norm_num : 0 < (1 : ℝ) / 4)]
      with z hz
    apply hresZeroDisk z
    have hdist  := Metric.mem_ball.mp hz
    rw [Metric.mem_ball, dist_zero_right]
    have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    calc
      _ ≤ ‖z - (1 / 2 : ℂ)‖ + ‖(1 / 2 : ℂ)‖ := by
        simpa using norm_add_le (z - (1 / 2 : ℂ)) (1 / 2 : ℂ)
      _ < 1 / 4 + 1 / 2 := by rw [dist_eq_norm] at hdist; linarith
      _ < 1 := by norm_num
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hresAnalytic
          (by fun_prop) (gaussCutPlane_starConvex.isPathConnected (by norm_num [gaussCutPlane]) |>.isConnected.isPreconnected) hcutBase hzeroNear

theorem gaussSlitPlane_isOpen_for_basis : IsOpen gaussSlitPlane := (isOpen_compl_singleton.preimage Complex.continuous_im).union
                                                                       (isOpen_Iio.preimage Complex.continuous_re)

/-- The Gauss operator is reflected by `z ↦ 1 - z`. -/
theorem gauss_reflect (f : ℂ → ℂ) (z : ℂ) :
    gaussHolomorphicOperator a b c (fun w => f (1 - w)) z = gaussHolomorphicOperator a b (1 + a + b - c) f (1 - z) := by
  have h (g : ℂ → ℂ) : deriv (fun w => g (1 - w)) = fun w => -deriv g (1 - w) := funext fun w => deriv_comp_const_sub g 1 w
  have h2 : deriv (fun w => -deriv f (1 - w)) z = deriv (deriv f) (1 - z) := by
    rw [deriv.fun_neg, h, neg_neg]
  simp only [gaussHolomorphicOperator, h, h2]
  ring

/-- Conjugating the Gauss operator by a function with logarithmic derivative `r`. -/
theorem gauss_gauge {P G r : ℂ → ℂ} {r' z : ℂ} (hP : ∀ᶠ w in 𝓝 z, HasDerivAt P (r w * P w) w) (hr : HasDerivAt r r' z) (hG : AnalyticAt ℂ G z) :
    gaussHolomorphicOperator a b c (fun w => P w * G w) z = P z * (z * (1 - z) * (deriv (deriv G) z + 2 * r z * deriv G z + (r' + r z ^ 2) * G z) +
      (c - (a + b + 1) * z) * (deriv G z + r z * G z) - a * b * G z) := by
  have h1 : deriv (fun w => P w * G w) =ᶠ[𝓝 z] fun w => P w * (r w * G w + deriv G w) := by
    filter_upwards [hP, hG.eventually_analyticAt] with w hP hG
    rw [(hP.fun_mul hG.differentiableAt.hasDerivAt).deriv]
    ring
  rw [gaussHolomorphicOperator, h1.deriv_eq, h1.self_of_nhds,
    (hP.self_of_nhds.fun_mul ((hr.fun_mul hG.differentiableAt.hasDerivAt).fun_add hG.deriv.differentiableAt.hasDerivAt)).deriv]
  ring

theorem hasDerivAt_cpow_log {z : ℂ} (hz : z ∈ Complex.slitPlane) (s : ℂ) : HasDerivAt (fun w : ℂ => w ^ s) (s / z * z ^ s) z := by
  convert (Complex.hasStrictDerivAt_cpow_const (c := s) hz).hasDerivAt using 1
  rw [Complex.cpow_sub _ _ (Complex.slitPlane_ne_zero hz), Complex.cpow_one]
  ring

include hH

/-- The reflected unpowered local solution at one solves the Gauss equation. -/
theorem gaussGMinus_holomorphicOperator_eq_zero (hδ : ∀ n : ℤ, c - a - b ≠ (n : ℂ)) :
    ∀ z ∈ gaussCutPlane, gaussHolomorphicOperator a b c (gaussGMinus H a b c) z = 0 := fun z hz =>
  (gauss_reflect a b c _ z).trans (gauss_family_holomorphicOperator_eq_zero hH a b _ (one_add_a_add_b_sub_c_ne_nat_neg _ _ _ hδ) _ (one_sub_gaussCutPlane_subset_gaussCutPlane hz))

/-- The powered second local solution at zero solves the Gauss equation. -/
theorem gaussFPlus_holomorphicOperator_eq_zero (hc : ∀ n : ℤ, c ≠ (n : ℂ)) :
    ∀ z ∈ gaussCutPlane, gaussHolomorphicOperator a b c (gaussFPlus H a b c) z = 0 := by
  intro z hz
  have hs := gaussCutPlane_subset_Complex_slitPlane hz
  have h0 := Complex.slitPlane_ne_zero hs
  have h := gauss_family_holomorphicOperator_eq_zero hH (a - c + 1) (b - c + 1) _ (two_sub_parameter_ne_nat_neg _ hc) z hz
  refine (gauss_gauge a b c ((Complex.isOpen_slitPlane.eventually_mem hs).mono fun w hw => hasDerivAt_cpow_log hw (1 - c)) ((hasDerivAt_inv h0).const_mul (1 - c))
    ((hH _ _ _ (two_sub_parameter_ne_nat_neg _ hc)).1.analyticOnNhd gaussSlitPlane_isOpen_for_basis z (gaussCutPlane_subset_gaussSlitPlane hz))).trans ?_
  refine mul_eq_zero_of_right _ (Eq.trans ?_ h)
  simp only [gaussHolomorphicOperator]
  field_simp
  ring

omit hH in
theorem gaussGPlus_eq_reflect (z : ℂ) : gaussGPlus H a b c z = gaussFPlus H a b (1 + a + b - c) (1 - z) := by
  simp only [gaussGPlus, gaussFPlus]
  ring_nf

/-- The powered second local solution at one solves the Gauss equation by reflection. -/
theorem gaussGPlus_holomorphicOperator_eq_zero (hδ : ∀ n : ℤ, c - a - b ≠ (n : ℂ)) :
    ∀ z ∈ gaussCutPlane, gaussHolomorphicOperator a b c (gaussGPlus H a b c) z = 0 := by
  intro z hz
  rw [funext (gaussGPlus_eq_reflect a b c), gauss_reflect]
  exact gaussFPlus_holomorphicOperator_eq_zero hH a b _ (fun n h => hδ (1 - n) (by push_cast; linear_combination -h)) _ (one_sub_gaussCutPlane_subset_gaussCutPlane hz)

omit hH

/-- A solution of the Gauss equation that is analytic and vanishes at the origin is zero there. -/
theorem gauss_solution_eventually_eq_zero {h : ℂ → ℂ} (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (hh : AnalyticAt ℂ h 0) (h0 : h 0 = 0)
    (hode : ∀ᶠ z in 𝓝 0, gaussHolomorphicOperator a b c h z = 0) : ∀ᶠ z in 𝓝 0, h z = 0 := by
  by_contra hne
  obtain ⟨m, g, hg, hg0, hEq⟩ := hh.exists_eventuallyEq_pow_smul_nonzero_iff.2 hne
  simp only [sub_zero, smul_eq_mul] at hEq
  obtain _ | m := m
  · have := hEq.self_of_nhds
    simp_all
  have h1 : ∀ᶠ z in 𝓝 0, deriv h z = z ^ m * ((m + 1) * g z + z * deriv g z) := by
    filter_upwards [hEq.eventually_nhds, hg.eventually_analyticAt] with z h1 h2
    rw [EventuallyEq.deriv_eq h1, ((hasDerivAt_pow (m + 1) z).fun_mul h2.differentiableAt.hasDerivAt).deriv]
    push_cast
    ring
  have h2 : ∀ᶠ z in 𝓝 0, z * deriv (deriv h) z = z ^ m * (m * ((m + 1) * g z + z * deriv g z) + z * ((m + 2) * deriv g z + z * deriv (deriv g) z)) := by
    filter_upwards [h1.eventually_nhds, hg.eventually_analyticAt] with z h1 h2
    rw [EventuallyEq.deriv_eq h1, ((hasDerivAt_pow m z).fun_mul ((h2.differentiableAt.hasDerivAt.const_mul (m + 1 : ℂ)).fun_add ((hasDerivAt_id' z).fun_mul h2.deriv.differentiableAt.hasDerivAt))).deriv]
    have h : z * (m * z ^ (m - 1)) = m * z ^ m := by
      rcases m with _ | m
      · simp
      · rw [Nat.add_sub_cancel]
        ring
    linear_combination ((m + 1) * g z + z * deriv g z) * h
  let K (z : ℂ) := (1 - z) * (m * ((m + 1) * g z + z * deriv g z) + z * ((m + 2) * deriv g z + z * deriv (deriv g) z)) + (c - (a + b + 1) * z) * ((m + 1) * g z + z * deriv g z) - a * b * (z * g z)
  have hK : K =ᶠ[𝓝[≠] 0] fun _ => 0 := by
    filter_upwards [(hode.and (h1.and (h2.and hEq))).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z ⟨e0, e1, e2, e3⟩ hz
    refine (mul_eq_zero.1 (?_ : z ^ m * K z = 0)).resolve_left (pow_ne_zero m hz)
    rw [gaussHolomorphicOperator, e1, e3] at e0
    linear_combination e0 - (1 - z) * e2
  have hc1 := hg.continuousAt
  have hc2 := hg.deriv.continuousAt
  have hc3 := hg.deriv.deriv.continuousAt
  have hK0 := ((ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (by fun_prop : ContinuousAt K 0) continuousAt_const).1 hK).self_of_nhds
  simp only [K] at hK0
  have h3 : ((m : ℂ) + 1) * g 0 ≠ 0 := mul_ne_zero (mod_cast m.succ_ne_zero) hg0
  exact hc m (eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 (by linear_combination hK0 : (c + m) * (((m : ℂ) + 1) * g 0) = 0)).resolve_right h3))

theorem one_sub_mem_slitPlane_iff {z : ℂ} : 1 - z ∈ Complex.slitPlane ↔ z ∈ gaussSlitPlane := by
  simp [Complex.mem_slitPlane_iff, gaussSlitPlane, or_comm]

theorem gaussSlitPlane_isPreconnected : IsPreconnected gaussSlitPlane := by
  convert (Complex.starConvex_one_slitPlane.isPathConnected Complex.one_mem_slitPlane).isConnected.isPreconnected.image (fun w => 1 - w) (by fun_prop) using 1
  ext z
  exact ⟨fun h => ⟨1 - z, one_sub_mem_slitPlane_iff.2 h, by ring⟩, by
    rintro ⟨w, hw, rfl⟩
    exact one_sub_mem_slitPlane_iff.1 (by simpa using hw)⟩

theorem gauss_operator_sub {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    gaussHolomorphicOperator a b c (fun w => f w - g w) z = gaussHolomorphicOperator a b c f z - gaussHolomorphicOperator a b c g z := by
  have h : deriv (fun w => f w - g w) =ᶠ[𝓝 z] fun w => deriv f w - deriv g w := by
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with w h1 h2
    exact deriv_fun_sub h1.differentiableAt h2.differentiableAt
  simp only [gaussHolomorphicOperator, h.deriv_eq, h.self_of_nhds, deriv_fun_sub hf.deriv.differentiableAt hg.deriv.differentiableAt]
  ring

include hH

theorem gauss_family_zero (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) : H a b c 0 = 1 := by
  rw [(hH a b c hc).2 0 (by simp), ordinaryHypergeometric_zero]

theorem gauss_family_operator_unitDisk (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) {z : ℂ} (hz : ‖z‖ < 1) : gaussHolomorphicOperator a b c (H a b c) z = 0 := by
  have h : H a b c =ᶠ[𝓝 z] ordinaryHypergeometric a b c := (Metric.isOpen_ball.eventually_mem (mem_ball_zero_iff.2 hz)).mono fun w hw => (hH a b c hc).2 w (mem_ball_zero_iff.1 hw)
  rw [← ordinaryHypergeometric_gaussEquation_on_unitDisk a b c hc z hz]
  simp only [gaussHolomorphicOperator, h.deriv.deriv_eq, h.deriv_eq, h.self_of_nhds]

/-- Euler's transformation of the Gauss function on the slit plane. -/
theorem gauss_euler_transform (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) :
    ∀ z ∈ gaussSlitPlane, H a b c z = (1 - z) ^ (c - a - b) * H (c - b) (c - a) c z := by
  have h1 := (hH a b c hc).1.analyticOnNhd gaussSlitPlane_isOpen_for_basis
  have h2 := (hH (c - b) (c - a) c hc).1.analyticOnNhd gaussSlitPlane_isOpen_for_basis
  have h3 : AnalyticOnNhd ℂ (fun z => (1 - z) ^ (c - a - b)) gaussSlitPlane := fun z hz => (analyticAt_const.sub analyticAt_id).cpow analyticAt_const (one_sub_mem_slitPlane_iff.2 hz)
  have h0 : (0 : ℂ) ∈ gaussSlitPlane := by simp [gaussSlitPlane]
  have key := gauss_solution_eventually_eq_zero a b c (h := fun z => H a b c z - (1 - z) ^ (c - a - b) * H (c - b) (c - a) c z) hc ((h1 0 h0).sub ((h3 0 h0).mul (h2 0 h0)))
    (by simp [gauss_family_zero hH _ _ _ hc]) ?_
  · exact h1.eqOn_of_preconnected_of_eventuallyEq (h3.mul h2) gaussSlitPlane_isPreconnected h0 (key.mono fun z h => sub_eq_zero.1 h)
  · filter_upwards [gaussSlitPlane_isOpen_for_basis.mem_nhds h0, Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz hz1
    have hz1 := mem_ball_zero_iff.1 hz1
    have hs := one_sub_mem_slitPlane_iff.2 hz
    have hs0 := Complex.slitPlane_ne_zero hs
    rw [gauss_operator_sub a b c (g := fun w => (1 - w) ^ (c - a - b) * H (c - b) (c - a) c w) (h1 z hz) ((h3 z hz).mul (h2 z hz)), gauss_family_operator_unitDisk hH a b c hc hz1, zero_sub, neg_eq_zero,
      gauss_gauge a b c (P := fun w => (1 - w) ^ (c - a - b)) (r := fun w => -(c - a - b) * (1 - w)⁻¹) (r' := -(c - a - b) * ((1 - z) ^ 2)⁻¹) ?_ ?_ (h2 z hz)]
    · refine mul_eq_zero_of_right _ (Eq.trans ?_ (gauss_family_operator_unitDisk hH (c - b) (c - a) c hc hz1))
      simp only [gaussHolomorphicOperator]
      field_simp
      ring
    · filter_upwards [gaussSlitPlane_isOpen_for_basis.mem_nhds hz] with w hw
      exact ((hasDerivAt_cpow_log (one_sub_mem_slitPlane_iff.2 hw) (c - a - b)).comp w ((hasDerivAt_id' w).const_sub 1)).congr_deriv (by ring)
    · exact (((hasDerivAt_inv hs0).comp z ((hasDerivAt_id' z).const_sub 1)).const_mul (-(c - a - b))).congr_deriv (by ring)

/-- The zero-basis Wronskian has its explicit value on the principal cut plane. -/
theorem gaussFPlus_wronskian_identity (hc : ∀ n : ℤ, c ≠ (n : ℂ)) :
    ∀ z ∈ gaussCutPlane,
      gaussFMinus H a b c z * deriv (gaussFPlus H a b c) z -
        deriv (gaussFMinus H a b c) z * gaussFPlus H a b c z =
          (1 - c) * z ^ (-c) * (1 - z) ^ (c - a - b - 1) := by
  have hc1 : ∀ n : ℕ, c ≠ -(n : ℂ) := fun n h => hc (-n) (by simpa using h)
  have hc2 := two_sub_parameter_ne_nat_neg _ hc
  set f := H a b c
  set v := H (a - c + 1) (b - c + 1) (2 - c)
  have hf : AnalyticOnNhd ℂ f gaussSlitPlane := (hH a b c hc1).1.analyticOnNhd gaussSlitPlane_isOpen_for_basis
  have hv : AnalyticOnNhd ℂ v gaussSlitPlane := (hH _ _ _ hc2).1.analyticOnNhd gaussSlitPlane_isOpen_for_basis
  let q (z : ℂ) := (1 - z) ^ (a + b + 1 - c)
  have hq : AnalyticOnNhd ℂ q gaussSlitPlane := fun z hz => (analyticAt_const.sub analyticAt_id).cpow analyticAt_const (one_sub_mem_slitPlane_iff.2 hz)
  let R (z : ℂ) := q z * (f z * ((1 - c) * v z + z * deriv v z) - z * deriv f z * v z)
  have hR : AnalyticOnNhd ℂ R gaussSlitPlane := by
    have := hf.deriv
    have := hv.deriv
    fun_prop
  have hball : Metric.ball (0 : ℂ) 1 ⊆ gaussSlitPlane := fun z hz => .inr ((Complex.re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz))
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hR' z (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv R z = 0 := by
    have hzs := hball hz
    have hs := one_sub_mem_slitPlane_iff.2 hzs
    have hs0 := Complex.slitPlane_ne_zero hs
    have e1 := gauss_family_operator_unitDisk hH a b c hc1 (mem_ball_zero_iff.1 hz)
    have e2 := gauss_family_operator_unitDisk hH (a - c + 1) (b - c + 1) _ hc2 (mem_ball_zero_iff.1 hz)
    have hq' : HasDerivAt q (-(a + b + 1 - c) / (1 - z) * q z) z := ((hasDerivAt_cpow_log hs (a + b + 1 - c)).comp z ((hasDerivAt_id' z).const_sub 1)).congr_deriv (by ring)
    have hf1 := (hf z hzs).differentiableAt.hasDerivAt
    have hv1 := (hv z hzs).differentiableAt.hasDerivAt
    have hf2 := (hf.deriv z hzs).differentiableAt.hasDerivAt
    have hv2 := (hv.deriv z hzs).differentiableAt.hasDerivAt
    rw [(hq'.fun_mul ((hf1.fun_mul ((hv1.const_mul (1 - c)).fun_add ((hasDerivAt_id' z).fun_mul hv2))).fun_sub (((hasDerivAt_id' z).fun_mul hf2).fun_mul hv1))).deriv]
    simp only [gaussHolomorphicOperator] at e1 e2
    field_simp
    linear_combination q z * f z * e2 - q z * v z * e1
  have hRc : EqOn R (fun _ => 1 - c) gaussSlitPlane := by
    refine hR.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const) gaussSlitPlane_isPreconnected (hball h0) ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds h0] with z hz
    rw [Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected (hR.mono hball).differentiableOn hR' hz h0]
    simp [R, q, f, v, gauss_family_zero hH _ _ _ hc1, gauss_family_zero hH _ _ _ hc2]
  intro z hz
  have hs := gaussCutPlane_subset_Complex_slitPlane hz
  have h0 := Complex.slitPlane_ne_zero hs
  have hzs := gaussCutPlane_subset_gaussSlitPlane hz
  have hq0 : q z ≠ 0 := Complex.cpow_ne_zero_iff.2 (.inl (Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_iff.2 hzs)))
  have h1 : z ^ (1 - c) = z * z ^ (-c) := by rw [sub_eq_add_neg, Complex.cpow_add _ _ h0, Complex.cpow_one]
  have h2 : deriv (gaussFPlus H a b c) z = (1 - c) / z * z ^ (1 - c) * v z + z ^ (1 - c) * deriv v z :=
    ((hasDerivAt_cpow_log hs (1 - c)).fun_mul (hv z hzs).differentiableAt.hasDerivAt).deriv
  have h3 : (1 - z) ^ (c - a - b - 1) = (q z)⁻¹ := by
    rw [← Complex.cpow_neg]
    ring_nf
  have h4 : R z = 1 - c := hRc hzs
  have h5 : f z * deriv (gaussFPlus H a b c) z - deriv f z * gaussFPlus H a b c z = R z * z ^ (-c) * (q z)⁻¹ := by
    rw [h2, show gaussFPlus H a b c z = z ^ (1 - c) * v z from rfl, h1]
    simp only [R]
    field_simp
  exact h5.trans (by rw [h4, h3])

/-- The one-basis Wronskian has its explicit value on the principal cut plane. -/
theorem gaussGPlus_wronskian_identity (hδ : ∀ n : ℤ, c - a - b ≠ (n : ℂ)) :
    ∀ z ∈ gaussCutPlane,
      gaussGMinus H a b c z * deriv (gaussGPlus H a b c) z -
        deriv (gaussGMinus H a b c) z * gaussGPlus H a b c z =
          -(c - a - b) * z ^ (-c) * (1 - z) ^ (c - a - b - 1) := by
  intro z hz
  have h := gaussFPlus_wronskian_identity hH a b (1 + a + b - c) (fun n h => hδ (1 - n) (by push_cast; linear_combination -h)) _ (one_sub_gaussCutPlane_subset_gaussCutPlane hz)
  rw [funext (gaussGPlus_eq_reflect a b c), show gaussGMinus H a b c = fun z => gaussFMinus H a b (1 + a + b - c) (1 - z) from rfl, deriv_comp_const_sub, deriv_comp_const_sub]
  rw [show -c = 1 + a + b - c - a - b - 1 by ring, show c - a - b - 1 = -(1 + a + b - c) by ring]
  rw [sub_sub_cancel] at h
  linear_combination -h

omit hH

include hU hf hz

/-- If the conjugate of `f` is analytic on an open set, the conjugate Wirtinger derivative of `f`
is real-differentiable there. -/
theorem differentiableAt_wirtingerBar_of_analytic_conjugate :
    DifferentiableAt ℝ (fun w => wirtingerBar f w) z := (Complex.differentiable_conj.differentiableAt.comp z (((show AnalyticOnNhd ℂ _ U by exact hf.deriv) z hz).differentiableAt.restrictScalars ℝ)).congr_of_eventuallyEq (by
                                                      filter_upwards [hU.mem_nhds hz] with w hw
                                                      exact wirtingerBar_eq_star_deriv_of_star_differentiableAt
                                                        (hf w hw).differentiableAt (by rfl))

/-- Two conjugate Wirtinger derivatives are the conjugate of the second ordinary derivative
whenever the conjugate of the original function is analytic near the evaluation point. -/
theorem wirtingerBar_wirtingerBar_eq_star_deriv_deriv_of_analytic_conjugate :
    wirtingerBar (fun w => wirtingerBar f w) z =
      star (deriv (deriv  fun w => star (f w) ) z) := by
  have hderivAt  := ((show AnalyticOnNhd ℂ .. by exact hf.deriv) z hz).differentiableAt
  change star (wirtingerZ (fun w => star _) z) = _
  rw [wirtingerZ_congr_of_eventuallyEq (by
exact Complex.differentiable_conj.differentiableAt.comp z (differentiableAt_wirtingerBar_of_analytic_conjugate hU hf hz)) (hderivAt.restrictScalars ℝ) (by
      filter_upwards [hU.mem_nhds hz] with w hw
      have hwEq := wirtingerBar_eq_star_deriv_of_star_differentiableAt
        (hf w hw).differentiableAt (by rfl)
      grind [star_star]), wirtingerZ_eq_deriv_of_differentiableAt hderivAt]

/-- The conjugate Wirtinger derivative of an antiholomorphic function is itself antiholomorphic. -/
theorem wirtingerZ_wirtingerBar_eq_zero_of_analytic_conjugate :
    wirtingerZ (fun w => wirtingerBar f w) z = 0 := by
  have hderivAt  := ((show AnalyticOnNhd ℂ .. by exact hf.deriv) z hz).differentiableAt
  exact (wirtingerZ_congr_of_eventuallyEq (differentiableAt_wirtingerBar_of_analytic_conjugate hU hf hz) ((Complex.differentiable_conj.differentiableAt ).comp z (hderivAt.restrictScalars ℝ)) (by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact wirtingerBar_eq_star_deriv_of_star_differentiableAt
        (hf w hw).differentiableAt (by rfl))).trans (wirtingerZ_star_eq_zero_of_differentiableAt hderivAt)

/-- Two conjugate Wirtinger derivatives are real-differentiable when the original function's
conjugate is analytic nearby. -/
theorem differentiableAt_wirtingerBar_wirtingerBar_of_analytic_conjugate :
    DifferentiableAt ℝ (fun w => wirtingerBar (fun u => wirtingerBar f u) w) z := ((Complex.differentiable_conj.differentiableAt
                                                                          ).comp z (((show AnalyticOnNhd ℂ _ U by exact hf.deriv).deriv z hz).differentiableAt.restrictScalars ℝ)).congr_of_eventuallyEq (by
                                                                                filter_upwards [hU.mem_nhds hz] with w hw
                                                                                exact wirtingerBar_wirtingerBar_eq_star_deriv_deriv_of_analytic_conjugate
                                                                                  hU hf hw)

/-- The second conjugate Wirtinger derivative is antiholomorphic whenever the original function's
conjugate is analytic. -/
theorem wirtingerZ_wirtingerBar_wirtingerBar_eq_zero_of_analytic_conjugate :
    wirtingerZ (fun w => wirtingerBar (fun u => wirtingerBar f u) w) z = 0 := by
  have hderiv2At  :=
    ((show AnalyticOnNhd ℂ .. by
      exact (show AnalyticOnNhd ℂ .. by exact hf.deriv).deriv) z hz).differentiableAt
  exact (wirtingerZ_congr_of_eventuallyEq (differentiableAt_wirtingerBar_wirtingerBar_of_analytic_conjugate hU hf hz) ((Complex.differentiable_conj.differentiableAt
                                                                                                             ).comp z (hderiv2At.restrictScalars ℝ)) (by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact wirtingerBar_wirtingerBar_eq_star_deriv_deriv_of_analytic_conjugate
        hU hf hw)).trans (wirtingerZ_star_eq_zero_of_differentiableAt hderiv2At)

end DOZZ.Proofs
