/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Hypergeom.ClassificationHermitianJets
public import DOZZ.Hypergeom.Planar.TaylorTail
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public noncomputable section

namespace DOZZ.Proofs

open FormalMultilinearSeries Polynomial

/-! The ordinary Gauss series satisfies its scalar equation on the unit disk. -/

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

private theorem gaussSeriesCoeff_eq (a b c : ℂ) (n : ℕ) :
    (gaussSeriesAtZero a b c).coeff n = ordinaryHypergeometricCoefficient a b c n := by
  change ordinaryHypergeometricSeries ℂ a b c n (fun _ => 1) = _
  rw [ordinaryHypergeometricSeries_apply_eq]
  simp

private theorem gaussFirstDerivativeSeries_coeff (a b c : ℂ) (n : ℕ) :
    (gaussFirstDerivativeSeries a b c).coeff n =
      (n + 1 : ℂ) * ordinaryHypergeometricCoefficient a b c (n + 1) := by
  change ((gaussSeriesAtZero a b c).derivSeries.coeff n) 1 = _
  rw [FormalMultilinearSeries.derivSeries_coeff_one]
  have hp := gaussSeriesCoeff_eq a b c (n + 1)
  grind

private theorem gaussZFirstDerivativeSeries_coeff_zero (a b c : ℂ) :
    (gaussZFirstDerivativeSeries a b c).coeff 0 = 0 := by
  rfl

private theorem gaussZFirstDerivativeSeries_coeff (a b c : ℂ) (n : ℕ) :
    (gaussZFirstDerivativeSeries a b c).coeff n =
      n * ordinaryHypergeometricCoefficient a b c n := by
  cases n with
  | zero => simp [gaussZFirstDerivativeSeries_coeff_zero]
  | succ n => have gaussZFirstDerivativeSeries_coeff_succ :
                  (gaussZFirstDerivativeSeries a b c).coeff (n + 1) =
                    (n + 1 : ℂ) * ordinaryHypergeometricCoefficient a b c (n + 1) := by
                change ((gaussSeriesAtZero a b c).derivSeries.coeff n) 1 = _
                rw [FormalMultilinearSeries.derivSeries_coeff_one]
                have hp := gaussSeriesCoeff_eq a b c (n + 1)
                grind
              simpa using gaussZFirstDerivativeSeries_coeff_succ

private theorem gaussOneSubZDerivativeSeries_coeff (a b c : ℂ) (n : ℕ) :
    (gaussOneSubZDerivativeSeries a b c).coeff n =
      ((n + 1) * ordinaryHypergeometricCoefficient a b c (n + 1) -
        n * ordinaryHypergeometricCoefficient a b c n) := by
  change (gaussFirstDerivativeSeries a b c).coeff n -
    (gaussZFirstDerivativeSeries a b c).coeff n = _
  rw [gaussFirstDerivativeSeries_coeff, gaussZFirstDerivativeSeries_coeff]

private theorem gaussZOneSubZDerivativeDerivativeSeries_coeff (a b c : ℂ) (n : ℕ) :
  (gaussZOneSubZDerivativeDerivativeSeries a b c).coeff n =
      n * (gaussOneSubZDerivativeSeries a b c).coeff n := by
  cases n with
  | zero =>
      simp only [Nat.cast_zero, zero_mul]
      rfl
  | succ n =>
      change ((gaussOneSubZDerivativeSeries a b c).derivSeries.coeff n) 1 = _
      simp

private theorem gaussSeriesCoeff_add' {p q : FormalMultilinearSeries ℂ ℂ ℂ} (n : ℕ) :
    (p + q).coeff n = p.coeff n + q.coeff n := rfl

private theorem gaussSeriesCoeff_sub' {p q : FormalMultilinearSeries ℂ ℂ ℂ} (n : ℕ) :
    (p - q).coeff n = p.coeff n - q.coeff n := rfl

private theorem gaussSeriesCoeff_smul' (x : ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ)
    (n : ℕ) : (x • p).coeff n = x • p.coeff n := rfl

private theorem gaussEquationResidualSeries_coeff (a b c : ℂ) (n : ℕ) :
    (gaussEquationResidualSeries a b c).coeff n =
      ((n + 1) * (n + c) * ordinaryHypergeometricCoefficient a b c (n + 1) -
        (n + a) * (n + b) * ordinaryHypergeometricCoefficient a b c n) := by
  rw [gaussEquationResidualSeries, gaussSeriesCoeff_sub', gaussSeriesCoeff_add',
    gaussSeriesCoeff_sub', gaussSeriesCoeff_smul', gaussSeriesCoeff_smul',
    gaussSeriesCoeff_smul', gaussZOneSubZDerivativeDerivativeSeries_coeff,
    gaussOneSubZDerivativeSeries_coeff, gaussZFirstDerivativeSeries_coeff,
    gaussFirstDerivativeSeries_coeff, gaussSeriesCoeff_eq]
  ring

private theorem gaussEquationResidualSeries_eq_zero (a b c : ℂ)
    (hc : ∀ n : ℕ, c ≠ -n) : gaussEquationResidualSeries a b c = 0 := by
  apply FormalMultilinearSeries.ext
  intro n
  apply FormalMultilinearSeries.coeff_eq_zero.mp
  rw [gaussEquationResidualSeries_coeff]
  exact sub_eq_zero.mpr (ordinaryHypergeometricCoefficient_gauss_recurrence a b c n hc)

private theorem hasFPowerSeriesOnBall_ordinaryHypergeometric (a b c : ℂ)
    (hc : ∀ n : ℕ, c ≠ -n) :
    HasFPowerSeriesOnBall (ordinaryHypergeometric a b c)
      (gaussSeriesAtZero a b c) 0 1 := by
  let p := gaussSeriesAtZero a b c
  exact p.hasFPowerSeriesOnBall (ordinaryHypergeometricSeries_radius_pos a b c hc) |>.mono (by norm_num) (ordinaryHypergeometricSeries_one_le_radius a b c hc)

/-- The ordinary Gauss series is analytic throughout its open unit disk when its denominator
parameter avoids nonpositive integers. -/
theorem ordinaryHypergeometric_analyticOnNhd_unitDisk (a b c : ℂ)
    (hc : ∀ n : ℕ, c ≠ -n) :
    AnalyticOnNhd ℂ (ordinaryHypergeometric a b c) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  have hzNorm : ‖z‖ < 1 := by
    simpa using hz
  have hznorm : ‖z‖₊ < 1 := by exact_mod_cast hzNorm
  exact (hasFPowerSeriesOnBall_ordinaryHypergeometric a b c hc).analyticAt_of_mem (by
    simpa [Metric.mem_eball, edist_eq_enorm_sub, enorm_eq_nnnorm, dist_zero_right] using
      (ENNReal.coe_lt_coe.mpr hznorm))

private theorem fderiv_apply_eq_mul_deriv (f : ℂ → ℂ) (z : ℂ) :
    (fderiv ℂ f z) z = z * deriv f z := by
  trans (fderiv ℂ f z) (z • 1)
  · simp
  trans z • (fderiv ℂ f z) 1
  · simp
  rfl

/-- On the open unit disk, the ordinary series solves the scalar Gauss equation. This is
the origin seed for the first-order continuation system; it includes terminating numerator cases. -/
theorem ordinaryHypergeometric_gaussEquation_on_unitDisk (a b c : ℂ)
    (hc : ∀ n : ℕ, c ≠ -n) :
    ∀ z : ℂ, ‖z‖ < 1 →
      gaussHolomorphicOperator a b c (ordinaryHypergeometric a b c) z = 0 := by
  let f : ℂ → ℂ := ordinaryHypergeometric a b c
  let g : ℂ → ℂ := fun z => deriv f z - z * deriv f z
  have hf := hasFPowerSeriesOnBall_ordinaryHypergeometric a b c hc
  have hdf := hf.fderiv
  let evalOne : (ℂ →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ 1
  have hfprimeComp := evalOne.comp_hasFPowerSeriesOnBall hdf
  have hfprime : HasFPowerSeriesOnBall (deriv f)
      (evalOne.compFormalMultilinearSeries (gaussSeriesAtZero a b c).derivSeries) 0 1 := by
    convert hfprimeComp using 1
    funext z
    exact fderiv_apply_one_eq_deriv
  have hzf : HasFPowerSeriesOnBall (fun z => z * deriv f z)
      (gaussZFirstDerivativeSeries a b c) 0 1 := by
    have h := hdf.unshift (z := (0 : ℂ))
    have heq : (fun z => 0 + (fderiv ℂ f z) (z - 0)) =
        (fun z => z * deriv f z) := by
      funext z
      simp
    simpa [gaussZFirstDerivativeSeries] using h.congr (fun z _ => congrFun heq z)
  have hg := hfprime.sub hzf
  have hzg : HasFPowerSeriesOnBall (fun z =>
      z * deriv g z) (gaussZOneSubZDerivativeDerivativeSeries a b c) 0 1 := by
    have heq : (fun z => 0 + (fderiv ℂ g z) (z - 0)) =
        (fun z => z * deriv g z) := by
      funext z
      simp
    simpa [gaussZOneSubZDerivativeDerivativeSeries, gaussOneSubZDerivativeSeries,
      gaussFirstDerivativeSeries] using (hg.fderiv |>.unshift (z := 0)).congr (fun z _ => congrFun heq z)
  have hresidual : HasFPowerSeriesOnBall
      (fun z => z * deriv g z - (a + b) • (z * deriv f z) +
        c • deriv f z - (a * b) • f z)
      (gaussEquationResidualSeries a b c) 0 1 := by
    convert (hzg.sub (hzf.const_smul (c := a + b))).add
        (hfprime.const_smul (c := c)) |>.sub (hf.const_smul (c := a * b)) using 1
    rfl
  intro z hz
  have hznorm : ‖z‖₊ < 1 := by exact_mod_cast hz
  have hzball : z ∈ Metric.eball 0 1 := by
    simpa [Metric.mem_eball, edist_eq_enorm_sub, enorm_eq_nnnorm, dist_zero_right] using
      (ENNReal.coe_lt_coe.mpr hznorm)
  have hsum := hresidual.sum hzball
  rw [gaussEquationResidualSeries_eq_zero a b c hc] at hsum
  have hres := hsum
  simp [FormalMultilinearSeries.sum] at hres
  have hfprimeDiff :=
    (hfprime.analyticAt_of_mem hzball).differentiableAt
  have hprod : HasDerivAt (fun w => w * deriv f w)
      (deriv f z + z * deriv (deriv f) z) z := by
    have hfun : (fun w => w * deriv f w) = (fun w => w) * deriv f := by
      funext w
      rfl
    simpa only [one_mul, id_def] using
      ((hasDerivAt_id z).mul hfprimeDiff.hasDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun hfun))
  have hgderiv : deriv g z =
      deriv (deriv f) z - (deriv f z + z * deriv (deriv f) z) := by
    erw [deriv_sub hfprimeDiff hprod.differentiableAt, hprod.deriv]
  have hsystem : gaussHolomorphicOperator a b c f z =
      z * deriv g z - (a + b) * (z * deriv f z) +
        c * deriv f z - (a * b) * f z := by
    simp only [hgderiv, gaussHolomorphicOperator]
    ring
  rwa [hsystem]

/-! Spatial differentiation of the ordinary Gauss series, with its parameter shift. -/

private theorem ordinaryHypergeometricCoefficient_derivative_shift (a b c : ℂ) (n : ℕ)
    (hc : ∀ k : ℕ, c ≠ -k) :
    ((n + 1) * ordinaryHypergeometricCoefficient a b c (n + 1)) =
      (a * b / c) * ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) n := by
  have hcShift : ∀ k : ℕ, c + 1 ≠ -k := by
    intro k h
    apply hc (k + 1)
    push_cast at h ⊢
    linear_combination h
  have hfact0 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hshift (x : ℂ) :
      (ascPochhammer ℂ (n + 1)).eval x =
        x * (ascPochhammer ℂ n).eval (x + 1) := by
    rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X]
    exact congrArg _ (by simp)
  simp only [ordinaryHypergeometricCoefficient]
  rw [show (n + 1).factorial = (n + 1 : ℂ) * n.factorial by
    exact_mod_cast Nat.factorial_succ n,
    hshift, hshift, hshift c]
  field_simp [hc 0, ordinaryHypergeometric_pochhammer_denominator_ne_zero n hcShift, hfact0]

private theorem ordinaryHypergeometricSeries_coeff' (a b c : ℂ) (n : ℕ) :
    (ordinaryHypergeometricSeries ℂ a b c).coeff n =
      ordinaryHypergeometricCoefficient a b c n := by
  change ordinaryHypergeometricSeries ℂ a b c n (fun _ => 1) = _
  rw [ordinaryHypergeometricSeries_apply_eq]
  simp

private theorem gaussFirstDerivativeSeries_coeff' (a b c : ℂ) (n : ℕ) :
    (gaussFirstDerivativeSeries a b c).coeff n =
      (n + 1) * ordinaryHypergeometricCoefficient a b c (n + 1) := by
  change ((gaussSeriesAtZero a b c).derivSeries.coeff n) 1 = _
  rw [FormalMultilinearSeries.derivSeries_coeff_one]
  have hcoeff : (gaussSeriesAtZero a b c).coeff (n + 1) =
      ordinaryHypergeometricCoefficient a b c (n + 1) := by
    change ordinaryHypergeometricSeries ℂ a b c (n + 1) (fun _ => 1) = _
    rw [ordinaryHypergeometricSeries_apply_eq]
    simp [ordinaryHypergeometricCoefficient]
  grind

private theorem formalSeries_coeff_smul' (x : ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ)
    (n : ℕ) : (x • p).coeff n = x • p.coeff n := rfl

/-- At every point of the open unit disk, the spatial derivative is the shifted Gauss series. -/
theorem ordinaryHypergeometric_hasDerivAt_unitDisk (a b c z : ℂ)
    (hc : ∀ k : ℕ, c ≠ -k) (hz : ‖z‖ < 1) :
    HasDerivAt (ordinaryHypergeometric a b c)
      (a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) z) z := by
  let S := ordinaryHypergeometricSeries ℂ a b c
  have hrad := ordinaryHypergeometricSeries_one_le_radius a b c hc
  have hz' : z ∈ Metric.eball 0 1 := by
    simpa [Metric.mem_eball, edist_eq_enorm_sub, enorm_eq_nnnorm, dist_zero_right] using
      (ENNReal.coe_lt_coe.mpr (by exact_mod_cast hz))
  have hle : 1 ≤ S.radius := by exact_mod_cast hrad
  have hpower : HasFPowerSeriesOnBall (ordinaryHypergeometric a b c) S 0 1 := by
    have hsum : ordinaryHypergeometric a b c = S.sum := rfl
    exact S.hasFPowerSeriesOnBall (ordinaryHypergeometricSeries_radius_pos a b c hc) |>.mono (by norm_num) hle
  let evalOne : (ℂ →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ 1
  have hprimeComp := evalOne.comp_hasFPowerSeriesOnBall hpower.fderiv
  have hprimeFun : HasFPowerSeriesOnBall
      (fun w => evalOne (fderiv ℂ (ordinaryHypergeometric a b c) w))
      (evalOne.compFormalMultilinearSeries S.derivSeries) 0 1 := hprimeComp
  conv at hprimeFun => arg 1; equals deriv (ordinaryHypergeometric a b c) =>
    funext w
    exact fderiv_apply_one_eq_deriv
  have hprime : HasFPowerSeriesOnBall (deriv (ordinaryHypergeometric a b c))
      (gaussFirstDerivativeSeries a b c) 0 1 := by
    assumption
  have hresult := (hpower.analyticAt_of_mem hz' |>.differentiableAt).hasDerivAt
  convert hresult using 1
  symm
  have ordinaryHypergeometricSeries_derivSeries_eq :
      gaussFirstDerivativeSeries a b c =
        (a * b / c) • ordinaryHypergeometricSeries ℂ (a + 1) (b + 1) (c + 1) := by
    apply FormalMultilinearSeries.ext
    intro n
    apply ContinuousMultilinearMap.ext_ring
    change (gaussFirstDerivativeSeries a b c).coeff n =
      ((a * b / c) • ordinaryHypergeometricSeries ℂ (a + 1) (b + 1) (c + 1)).coeff n
    simp [formalSeries_coeff_smul', gaussFirstDerivativeSeries_coeff',
      ordinaryHypergeometricSeries_coeff', smul_eq_mul]
    rw [ordinaryHypergeometricCoefficient_derivative_shift a b c n hc]
  trans (gaussFirstDerivativeSeries a b c).sum z
  · simpa using hprime.sum hz'
  rw [ordinaryHypergeometricSeries_derivSeries_eq,
    ← FormalMultilinearSeries.const_smul_sum_apply]
  rfl

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter
open scoped Topology

/-! Parameter regularity of spatial derivatives on the ordinary-series disk. -/

/-- The spatial derivative of any characterized family is the shifted-series value on the unit
disk. This uses only its ordinary-series characterization and is independent of the chosen
global continuation. -/
theorem IsGaussHypergeometricFamily.hasDerivAt_unitDisk
    {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H) (a b c z : ℂ)
    (hc : ∀ n : ℕ, c ≠ -n) (hz : ‖z‖ < 1) :
    HasDerivAt (H a b c)
      (a * b / c * H (a + 1) (b + 1) (c + 1) z) z := by
  have hchar := hH a b c hc
  have hseries := ordinaryHypergeometric_hasDerivAt_unitDisk a b c z hc hz
  have hzball : z ∈ Metric.ball 0 1 := by
    simpa using hz
  conv at hseries => arg 2; rhs; equals H (a + 1) (b + 1) (c + 1) z =>
    symm
    have hcShift : ∀ n : ℕ, c + 1 ≠ -n := by
      intro n heq
      apply hc (n + 1)
      push_cast at heq ⊢
      linear_combination heq
    exact (hH (a + 1) (b + 1) (c + 1) hcShift).2 z hz
  exact hseries.congr_of_eventuallyEq (by
    filter_upwards [Metric.isOpen_ball.mem_nhds hzball] with w hw
    have hwnorm : ‖w‖ < 1 := by
      simpa using hw
    exact hchar.2 w hwnorm)

/-- At each admissible parameter tuple, the spatial derivative at a fixed unit-disk point varies
holomorphically with all three parameters. This supplies the derivative entries in the midpoint
Cramer formulas for the connection matrix. -/
theorem IsGaussHypergeometricFamily.differentiableAt_params_deriv_unitDisk
    {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H) {p : ℂ × ℂ × ℂ}
    (hp : p ∈ gaussParameterPoleFreeDomain) {z : ℂ} (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (fun q =>
      deriv (H q.1 q.2.1 q.2.2) z) p := by
  let shift : ℂ × ℂ × ℂ → ℂ × ℂ × ℂ := fun q => q + (1, 1, 1)
  have hpShift : (p.1 + 1, p.2.1 + 1, p.2.2 + 1) ∈ gaussParameterPoleFreeDomain := by
    intro n hn
    apply hp (n + 1)
    push_cast at hn ⊢
    linear_combination hn
  have hshiftOn :=
    IsGaussHypergeometricFamily.differentiableOn_params_unitDisk hH hz
  have hshiftMap : DifferentiableAt ℂ shift p := by
    fun_prop
  have hshiftComp := ((hshiftOn (shift p) hpShift).differentiableAt
    (gaussParameterPoleFreeDomain_isOpen.mem_nhds hpShift)).comp p hshiftMap
  have hpC : p.2.2 ≠ 0 := by
    intro hzero
    exact hp 0 (by simpa using hzero)
  have hfactor : DifferentiableAt ℂ
      (fun q => q.1 * q.2.1 / q.2.2) p := by
    fun_prop
  have hright :=
    hfactor.mul hshiftComp
  exact hright.congr_of_eventuallyEq (by
    filter_upwards [gaussParameterPoleFreeDomain_isOpen.mem_nhds hp] with q hq
    exact (IsGaussHypergeometricFamily.hasDerivAt_unitDisk hH
      _ _ _ z hq hz).deriv)

/-! Parameter regularity of the spatial derivatives in the midpoint connection matrix. -/

private def midpointFPlusParameters (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (p.1 - p.2.2 + 1, p.2.1 - p.2.2 + 1, 2 - p.2.2)

private def midpointGMinusParameters (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (p.1, p.2.1, 1 + p.1 + p.2.1 - p.2.2)

private def midpointGPlusParameters (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (p.2.2 - p.2.1, p.2.2 - p.1, 1 + p.2.2 - p.1 - p.2.1)

private theorem midpointFPlusParameters_mem
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain) :
    midpointFPlusParameters p ∈ gaussParameterPoleFreeDomain := by
  intro n hn
  exact (hp.1 (n + 2)) (by
    trans n + 2
    · dsimp [midpointFPlusParameters] at hn
      linear_combination -hn
    push_cast; ring)

private theorem midpointGMinusParameters_mem
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain) :
    midpointGMinusParameters p ∈ gaussParameterPoleFreeDomain := by
  intro n hn
  exact (hp.2 (n + 1)) (by
    trans n + 1
    · dsimp [midpointGMinusParameters] at hn
      linear_combination -hn
    push_cast; ring)

private theorem midpointGPlusParameters_mem
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain) :
    midpointGPlusParameters p ∈ gaussParameterPoleFreeDomain := by
  intro n hn
  let m := -((n : ℤ) + 1)
  apply (hp.2 m)
  calc
    p.2.2 - p.1 - p.2.1 = -(n + 1) := (by
      dsimp [midpointGPlusParameters] at hn
      linear_combination hn)
    _ = -((n + 1 : ℤ) : ℂ) := by push_cast; ring
    _ = (m : ℂ) := by simp [m, Int.cast_neg]

private theorem familyParameterValue_comp_differentiableAt
    {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H) (p : ℂ × ℂ × ℂ)
    (S : ℂ × ℂ × ℂ → ℂ × ℂ × ℂ)
    (hS : S p ∈ gaussParameterPoleFreeDomain)
    (hSDiff : DifferentiableAt ℂ S p) (z : ℂ) (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (fun q => H (S q).1 (S q).2.1 (S q).2.2 z) p := by
  have hAt :=
    (IsGaussHypergeometricFamily.differentiableOn_params_unitDisk hH hz (S p) hS).differentiableAt
      (gaussParameterPoleFreeDomain_isOpen.mem_nhds hS)
  fun_prop

private theorem familyParameterDeriv_comp_differentiableAt
    {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H) (p : ℂ × ℂ × ℂ)
    (S : ℂ × ℂ × ℂ → ℂ × ℂ × ℂ)
    (hS : S p ∈ gaussParameterPoleFreeDomain)
    (hSDiff : DifferentiableAt ℂ S p) (z : ℂ) (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ
      (fun q => deriv (H (S q).1 (S q).2.1 (S q).2.2) z) p := by
  exact (IsGaussHypergeometricFamily.differentiableAt_params_deriv_unitDisk hH hS hz).comp p hSDiff

private theorem gaussSlitPlane_isOpen_for_connection : IsOpen gaussSlitPlane := by
  exact (isOpen_compl_singleton.preimage Complex.continuous_im).union
    (isOpen_Iio.preimage Complex.continuous_re)

private theorem gaussFPlus_deriv_midpoint_formula
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (p : ℂ × ℂ × ℂ) (hp : p ∈ gaussConnectionParameterDomain) :
    deriv (gaussFPlus H p.1 p.2.1 p.2.2) (1 / 2) =
      (1 - p.2.2) * (1 / 2) ^ (-p.2.2) *
          H (p.1 - p.2.2 + 1) (p.2.1 - p.2.2 + 1) (2 - p.2.2) (1 / 2) +
        (1 / 2) ^ (1 - p.2.2) *
          deriv (H (p.1 - p.2.2 + 1) (p.2.1 - p.2.2 + 1) (2 - p.2.2)) (1 / 2) := by
  have hC := midpointFPlusParameters_mem hp
  have hCfree : ∀ n : ℕ, (2 - p.2.2) ≠ -n := by
    intro n
    exact hC n
  have hmid : (1 / 2) ∈ gaussSlitPlane := by norm_num [gaussSlitPlane]
  have hHAt :=
    (hH (p.1 - p.2.2 + 1) (p.2.1 - p.2.2 + 1) (2 - p.2.2)
      hCfree).1 (1 / 2) hmid |>.differentiableAt
      (gaussSlitPlane_isOpen_for_connection.mem_nhds hmid)
  have hpowAt : DifferentiableAt ℂ (· ^ (1 - p.2.2)) (1 / 2 : ℂ) :=
    differentiableAt_id.cpow_const (Or.inl (by norm_num))
  have hpowDeriv : deriv (· ^ (1 - p.2.2)) (1 / 2) =
      (1 - p.2.2) * (1 / 2) ^ (-p.2.2) := by
    have hmidCut : (1 / 2) ∈ gaussCutPlane := by norm_num [gaussCutPlane]
    simpa only [show (1 - p.2.2) - 1 = -p.2.2 by ring] using Complex.deriv_cpow_const (c := 1 - p.2.2)
      (gaussCutPlane_subset_Complex_slitPlane hmidCut)
  erw [(hpowAt.hasDerivAt.mul hHAt.hasDerivAt).deriv, hpowDeriv]

/-- The derivative of the first zero-basis function at the midpoint varies holomorphically in
the connection parameters. -/
theorem gaussFMinus_midpoint_deriv_differentiableAt_params
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain) :
    DifferentiableAt ℂ
      (fun q => deriv (gaussFMinus H q.1 q.2.1 q.2.2) (1 / 2 : ℂ)) p := by
  have h := familyParameterDeriv_comp_differentiableAt hH p id (by
      intro n hn
      apply hp.1 (-n)
      simpa using hn) (by fun_prop)
    (1 / 2 : ℂ) (by norm_num)
  assumption

/-- The derivative of the second zero-basis function at the midpoint varies holomorphically in
the connection parameters. -/
theorem gaussFPlus_midpoint_deriv_differentiableAt_params
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain) :
    DifferentiableAt ℂ
      (fun q => deriv (gaussFPlus H q.1 q.2.1 q.2.2) (1 / 2 : ℂ)) p := by
  have hSdiff : DifferentiableAt ℂ midpointFPlusParameters p := by
    fun_prop [midpointFPlusParameters]
  have hval := familyParameterValue_comp_differentiableAt hH p midpointFPlusParameters
    (midpointFPlusParameters_mem hp) hSdiff (1 / 2 : ℂ) (by norm_num)
  have hder := familyParameterDeriv_comp_differentiableAt hH p midpointFPlusParameters
    (midpointFPlusParameters_mem hp) hSdiff (1 / 2 : ℂ) (by norm_num)
  have hexp : DifferentiableAt ℂ (1 - ·.2.2) p := by fun_prop
  have hpow : DifferentiableAt ℂ
      (fun q => (1 / 2 : ℂ) ^ (1 - q.2.2)) p :=
    hexp.const_cpow (Or.inl (by norm_num))
  have hcoeff : DifferentiableAt ℂ (1 - ·.2.2) p := by fun_prop
  have hpowNeg : DifferentiableAt ℂ
      (fun q => (1 / 2 : ℂ) ^ (-q.2.2)) p := by
    refine DifferentiableAt.const_cpow ?_ (Or.inl (by norm_num))
    fun_prop
  exact (((hcoeff.mul hpowNeg).mul hval).add (hpow.mul hder)).congr_of_eventuallyEq (by
    filter_upwards [gaussConnectionParameterDomain_isOpen.mem_nhds hp] with q hq
    exact gaussFPlus_deriv_midpoint_formula hH q hq)

private theorem gaussGMinus_deriv_midpoint_formula
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (p : ℂ × ℂ × ℂ) (hp : p ∈ gaussConnectionParameterDomain) :
    deriv (gaussGMinus H p.1 p.2.1 p.2.2) (1 / 2) =
      -deriv (H p.1 p.2.1 (1 + p.1 + p.2.1 - p.2.2)) (1 / 2) := by
  have hchar := hH p.1 p.2.1 (1 + p.1 + p.2.1 - p.2.2) (by
    intro n
    exact midpointGMinusParameters_mem hp n)
  have hmid : (1 / 2) ∈ gaussSlitPlane := by norm_num [gaussSlitPlane]
  have hHAt' : DifferentiableAt ℂ
      (H p.1 p.2.1 (1 + p.1 + p.2.1 - p.2.2)) (1 - (1 / 2)) := by
    convert (hchar.1 (1 / 2) hmid |>.differentiableAt
      (gaussSlitPlane_isOpen_for_connection.mem_nhds hmid)) using 1; norm_num
  have hcomp := hHAt'.hasDerivAt.comp (1 / 2) ((hasDerivAt_id (1 / 2)).const_sub 1)
  refine Eq.trans hcomp.deriv ?_
  norm_num

/-- The derivative of the first one-basis function at the midpoint varies holomorphically in
the connection parameters. -/
theorem gaussGMinus_midpoint_deriv_differentiableAt_params
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain) :
    DifferentiableAt ℂ
      (fun q => deriv (gaussGMinus H q.1 q.2.1 q.2.2) (1 / 2)) p := by
  have hSdiff : DifferentiableAt ℂ midpointGMinusParameters p := by
    fun_prop [midpointGMinusParameters]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ (by
    filter_upwards [gaussConnectionParameterDomain_isOpen.mem_nhds hp] with q hq
    exact gaussGMinus_deriv_midpoint_formula hH q hq)
  have hcomp := familyParameterDeriv_comp_differentiableAt hH p midpointGMinusParameters
    (midpointGMinusParameters_mem hp) hSdiff (1 / 2 : ℂ) (by norm_num)
  simpa [midpointGMinusParameters] using hcomp.neg

private theorem gaussGPlus_deriv_midpoint_formula
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (p : ℂ × ℂ × ℂ) (hp : p ∈ gaussConnectionParameterDomain) :
    deriv (gaussGPlus H p.1 p.2.1 p.2.2) (1 / 2) =
      -(p.2.2 - p.1 - p.2.1) * (1 / 2) ^ (p.2.2 - p.1 - p.2.1 - 1) *
          H (p.2.2 - p.2.1) (p.2.2 - p.1) (1 + p.2.2 - p.1 - p.2.1) (1 / 2) -
        (1 / 2) ^ (p.2.2 - p.1 - p.2.1) *
          deriv (H (p.2.2 - p.2.1) (p.2.2 - p.1) (1 + p.2.2 - p.1 - p.2.1))
            (1 / 2) := by
  have hCfree : ∀ n : ℕ, (1 + p.2.2 - p.1 - p.2.1) ≠ -n := by
    intro n
    exact midpointGPlusParameters_mem hp n
  have hmid : (1 / 2) ∈ gaussCutPlane := by norm_num [gaussCutPlane]
  have hmidSlit := gaussCutPlane_subset_gaussSlitPlane hmid
  have hargSlit := gaussCutPlane_subset_Complex_slitPlane hmid
  have hHAt' : DifferentiableAt ℂ
      (H (p.2.2 - p.2.1) (p.2.2 - p.1) (1 + p.2.2 - p.1 - p.2.1))
      (1 - (1 / 2)) := by
    convert ((hH (p.2.2 - p.2.1) (p.2.2 - p.1)
      (1 + p.2.2 - p.1 - p.2.1) hCfree).1 (1 / 2) hmidSlit |>.differentiableAt
      (gaussSlitPlane_isOpen_for_connection.mem_nhds hmidSlit)) using 1; norm_num
  have hargAt : DifferentiableAt ℂ (1 - ·) (1 / 2 : ℂ) := by fun_prop
  have hmap := (hasDerivAt_id (1 / 2 : ℂ)).const_sub 1
  have hpowOneAt' : DifferentiableAt ℂ
      (· ^ (p.2.2 - p.1 - p.2.1)) (1 - (1 / 2 : ℂ)) := by
    convert differentiableAt_id.cpow_const
      (c := p.2.2 - p.1 - p.2.1) hargSlit using 1 <;> norm_num
  have hpowDeriv : deriv (fun z => (1 - z) ^ (p.2.2 - p.1 - p.2.1))
      (1 / 2) = -(p.2.2 - p.1 - p.2.1) *
        (1 / 2) ^ (p.2.2 - p.1 - p.2.1 - 1) := by
    have hargSlit' : (1 - (1 / 2)) ∈ Complex.slitPlane := by
      convert hargSlit using 1; norm_num
    have hpow'' : deriv (· ^ (p.2.2 - p.1 - p.2.1))
        (1 - (1 / 2)) = (p.2.2 - p.1 - p.2.1) *
          (1 / 2) ^ (p.2.2 - p.1 - p.2.1 - 1) := by
      convert Complex.deriv_cpow_const
        hargSlit' using 1; norm_num
    conv_lhs => lhs; change ((fun w : ℂ => w ^ (p.2.2 - p.1 - p.2.1)) ∘
      (fun z : ℂ => 1 - z))
    rw [(hpowOneAt'.hasDerivAt.comp (1 / 2) hmap).deriv, hpow'']
    ring
  change deriv ((fun z => (1 - z) ^ (p.2.2 - p.1 - p.2.1)) *
      (H (p.2.2 - p.2.1) (p.2.2 - p.1) (1 + p.2.2 - p.1 - p.2.1) ∘
        (1 - ·))) (1 / 2) = _
  rw [((hargAt.cpow_const (Or.inl (by norm_num))).hasDerivAt.mul (hHAt'.hasDerivAt.comp (1 / 2) hmap)).deriv, hpowDeriv]
  norm_num [Function.comp_def]
  ring

/-- The derivative of the second one-basis function at the midpoint varies holomorphically in
the connection parameters. -/
theorem gaussGPlus_midpoint_deriv_differentiableAt_params
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain) :
    DifferentiableAt ℂ
      (fun q => deriv (gaussGPlus H q.1 q.2.1 q.2.2) (1 / 2 : ℂ)) p := by
  have hSdiff : DifferentiableAt ℂ midpointGPlusParameters p := by
    fun_prop [midpointGPlusParameters]
  have hval := familyParameterValue_comp_differentiableAt hH p midpointGPlusParameters
    (midpointGPlusParameters_mem hp) hSdiff (1 / 2 : ℂ) (by norm_num)
  have hder := familyParameterDeriv_comp_differentiableAt hH p midpointGPlusParameters
    (midpointGPlusParameters_mem hp) hSdiff (1 / 2 : ℂ) (by norm_num)
  have hdelta : DifferentiableAt ℂ
      (fun q => q.2.2 - q.1 - q.2.1) p := by fun_prop
  have hpow : DifferentiableAt ℂ
      (fun q => (1 / 2 : ℂ) ^ (q.2.2 - q.1 - q.2.1)) p :=
    hdelta.const_cpow (Or.inl (by norm_num))
  have hdeltaSub : DifferentiableAt ℂ
      (fun q => q.2.2 - q.1 - q.2.1 - 1) p := by fun_prop
  have hpowSub : DifferentiableAt ℂ
      (fun q => (1 / 2 : ℂ) ^ (q.2.2 - q.1 - q.2.1 - 1)) p :=
    hdeltaSub.const_cpow (Or.inl (by norm_num))
  have hcoeff : DifferentiableAt ℂ
      (fun q => -(q.2.2 - q.1 - q.2.1)) p := by fun_prop
  exact (((hcoeff.mul hpowSub).mul hval).sub (hpow.mul hder)).congr_of_eventuallyEq (by
    filter_upwards [gaussConnectionParameterDomain_isOpen.mem_nhds hp] with q hq
    exact gaussGPlus_deriv_midpoint_formula hH q hq)

end DOZZ.Proofs

section

/-! Successive one-variable continuation on the nonresonant Gauss parameter domain. -/

namespace DOZZ.Proofs

open Filter
open scoped Topology

/-- The integer lattice excluded by the two connection exponents. -/
def gaussConnectionIntegerRange : Set ℂ := Set.range fun n : ℤ => (n : ℂ)

private theorem gaussConnectionIntegerRange_isClosed :
    IsClosed gaussConnectionIntegerRange := by
  exact Complex.isometry_intCast.isClosedEmbedding.isClosed_range

private theorem gaussNonintegerDomain_isOpen :
    IsOpen gaussConnectionIntegerRangeᶜ :=
  gaussConnectionIntegerRange_isClosed.isOpen_compl

private theorem gaussNonintegerDomain_isPreconnected :
    IsPreconnected gaussConnectionIntegerRangeᶜ := by
  exact (Set.Countable.isPathConnected_compl_of_one_lt_rank
    (by norm_num) (Set.countable_range fun n : ℤ => (n : ℂ))).isConnected.isPreconnected

/-- Convert the product coordinates `(c, δ, a)` to the source parameter order `(a,b,c)`. -/
def gaussConnectionCoordinates (c δ a : ℂ) : ℂ × ℂ × ℂ :=
  (a, c - δ - a, c)

/-- Analytic continuation in one coordinate, starting from real data near a real point. -/
private theorem gauss_extend_coordinate {f g : ℂ × ℂ × ℂ → ℂ}
    (hf : ∀ p ∈ gaussConnectionParameterDomain, DifferentiableAt ℂ f p)
    (hg : ∀ p ∈ gaussConnectionParameterDomain, DifferentiableAt ℂ g p)
    {S : Set ℂ} (ho : IsOpen S) (hs : IsPreconnected S) {x : ℝ} (hx : (x : ℂ) ∈ S)
    (p : ℂ → ℂ × ℂ × ℂ) (hd : Differentiable ℂ p)
    (hp : ∀ z ∈ S, p z ∈ gaussConnectionParameterDomain)
    (he : ∀ᶠ t : ℝ in 𝓝 x, f (p t) = g (p t)) {z : ℂ} (hz : z ∈ S) : f (p z) = g (p z) := by
  have an (F : ℂ × ℂ × ℂ → ℂ)
      (h : ∀ q ∈ gaussConnectionParameterDomain, DifferentiableAt ℂ F q) :
      AnalyticOnNhd ℂ (F ∘ p) S :=
    DifferentiableOn.analyticOnNhd (fun w hw =>
      ((h _ (hp w hw)).comp w (hd w)).differentiableWithinAt) ho
  refine AnalyticOnNhd.eqOn_of_preconnected_of_mem_closure (an f hf) (an g hg) hs hx ?_ hz
  apply mem_closure_of_tendsto (Complex.continuous_ofReal.continuousWithinAt (s := {x}ᶜ))
  filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with t ht h
  exact ⟨h, fun h' => ht (Complex.ofReal_injective h')⟩

/-- Both Euler regions give uniqueness on the full nonresonant domain. In coordinates
`(c, δ, a)` this is `(ℂ \ ℤ) × (ℂ \ ℤ) × ℂ`. Continue directly from a real box in the
chosen excess range `D`, first in `a`, then in `δ`, then in `c`. -/
theorem gauss_connection_unique {f g : ℂ × ℂ × ℂ → ℂ}
    (hf : ∀ p ∈ gaussConnectionParameterDomain, DifferentiableAt ℂ f p)
    (hg : ∀ p ∈ gaussConnectionParameterDomain, DifferentiableAt ℂ g p)
    {D : Set ℝ} (ho : IsOpen D) (d : ℝ) (hd : d ∈ D) (hd₀ : d ≠ 0) (hd₁ : |d| < 5 / 16)
    (he : ∀ a b c : ℝ, 0 < a → 0 < b → a < c → b < c → c < 1 → c - a - b ∈ D →
      (c : ℂ) ∈ gaussConnectionIntegerRangeᶜ →
      ((c - a - b : ℝ) : ℂ) ∈ gaussConnectionIntegerRangeᶜ → f (a, b, c) = g (a, b, c))
    {a b c : ℂ} (hp : (a, b, c) ∈ gaussConnectionParameterDomain) : f (a, b, c) = g (a, b, c) := by
  let S := gaussConnectionIntegerRangeᶜ
  have small {x : ℝ} (hx : x ≠ 0) (hx' : |x| < 1) : (x : ℂ) ∈ S := by
    rintro ⟨n, hn⟩
    change (n : ℂ) = x at hn
    norm_cast at hn
    subst x
    norm_cast at hx hx'
    rw [abs_lt] at hx'
    omega
  have hC := small (x := 3/4) (by norm_num) (by norm_num)
  have hD := small hd₀ (by linarith)
  have hn {x : ℝ} (h : (x : ℂ) ∈ S) : ∀ᶠ t : ℝ in 𝓝 x, (t : ℂ) ∈ S :=
    Complex.continuous_ofReal.continuousAt.eventually (gaussNonintegerDomain_isOpen.mem_nhds h)
  have hcoord {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) (z : ℂ) :
      gaussConnectionCoordinates x y z ∈ gaussConnectionParameterDomain := by
    simpa [gaussConnectionCoordinates, gaussConnectionParameterDomain, S,
      gaussConnectionIntegerRange, eq_comm] using And.intro hx hy
  have hp' : c ∈ S ∧ c - a - b ∈ S := by
    simpa [S, gaussConnectionIntegerRange, gaussConnectionParameterDomain, eq_comm] using hp
  have eq : f (gaussConnectionCoordinates c (c - a - b) a) =
      g (gaussConnectionCoordinates c (c - a - b) a) := by
    refine gauss_extend_coordinate hf hg gaussNonintegerDomain_isOpen
      gaussNonintegerDomain_isPreconnected hC (gaussConnectionCoordinates · (c - a - b) a)
      (by unfold gaussConnectionCoordinates; fun_prop) (fun _ hx => hcoord hx hp'.2 _) ?_ hp'.1
    filter_upwards [hn hC, Ioo_mem_nhds (show 11/16 < (3:ℝ)/4 by norm_num)
      (show (3:ℝ)/4 < 1 by norm_num)] with x hx h₁
    refine gauss_extend_coordinate hf hg gaussNonintegerDomain_isOpen
      gaussNonintegerDomain_isPreconnected hD (gaussConnectionCoordinates x · a)
      (by unfold gaussConnectionCoordinates; fun_prop) (fun _ hy => hcoord hx hy _) ?_ hp'.2
    filter_upwards [hn hD, ho.mem_nhds hd, Ioo_mem_nhds (abs_lt.mp hd₁).1
      (abs_lt.mp hd₁).2] with y hy hyD h₂
    refine gauss_extend_coordinate hf hg isOpen_univ isPreconnected_univ
      (x := 1/3) (Set.mem_univ _) (gaussConnectionCoordinates x y)
      (by unfold gaussConnectionCoordinates; fun_prop) (fun _ _ => hcoord hx hy _) ?_ (Set.mem_univ a)
    filter_upwards [Ioo_mem_nhds (show 5/16 < (1:ℝ)/3 by norm_num)
      (show (1:ℝ)/3 < 6/16 by norm_num)] with z hz
    obtain ⟨l₁, r₁⟩ := h₁
    obtain ⟨l₂, r₂⟩ := h₂
    obtain ⟨l₃, r₃⟩ := hz
    have heq : x - z - (x - y - z) = y := by ring
    simpa [gaussConnectionCoordinates] using he z (x-y-z) x (by linarith) (by linarith)
      (by linarith) (by linarith) r₁ (heq.symm ▸ hyD) hx (by rw [heq]; exact hy)
  rwa [show gaussConnectionCoordinates c (c - a - b) a = (a, b, c) by
    simp [gaussConnectionCoordinates]; ring] at eq

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory Set
open scoped Topology

/-! Real Euler-kernel endpoint estimates used to evaluate connection coefficients. -/

/-- The real Euler kernel before division by its beta normalization. -/
def realGaussEulerKernelIntegral (a b c x : ℝ) : ℝ :=
  ∫ t : ℝ in Ioc 0 1,
    t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a)

/-- The real beta density with positive parameters is integrable on `(0,1]`. -/
theorem realEulerBetaWeight_integrable (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (fun t : ℝ => t ^ (p - 1) * (1 - t) ^ (q - 1)) (Ioc 0 1) := by
  have hcomplex : IntervalIntegrable
      (fun t : ℝ => (t : ℂ) ^ ((p : ℂ) - 1) * (1 - (t : ℂ)) ^ ((q : ℂ) - 1))
      volume 0 1 := by
    apply Complex.betaIntegral_convergent
    · simp [Complex.ofReal_re]; linarith
    · simp [Complex.ofReal_re]; linarith
  have hcast : IntegrableOn
      (fun t => (t ^ (p - 1) * (1 - t) ^ (q - 1) : ℝ) : ℝ → ℂ)
      (Ioc 0 1) := by
    apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      (by norm_num)).mp hcomplex).congr_fun
    · intro t ht
      change _ * _ =
        ((t ^ (p - 1) * (1 - t) ^ (q - 1) : ℝ) : ℂ)
      conv_lhs => lhs; rw [show p - 1 = ((p - 1 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (le_of_lt ht.1)]
      conv_lhs => rhs; rw [show (q : ℂ) - 1 = ((q - 1 : ℝ) : ℂ) by push_cast; ring,
        show (1 : ℂ) - (t : ℝ) = ((1 - t : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (by linarith [ht.2])]
      rw [Complex.ofReal_mul]
    · exact measurableSet_Ioc
  exact (IntegrableOn.iff_ofReal).mpr hcast

/-- The Euler kernel converges to the beta density at `z=1` from below, whenever the endpoint
exponents are integrable. This is the dominated-convergence step in Gauss's endpoint formula. -/
theorem realGaussEulerKernelIntegral_tendsto_one (a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hδ : 0 < c - a - b) :
    Tendsto (realGaussEulerKernelIntegral a b c)
      (𝓝[Iio 1] 1)
      (𝓝 (∫ t : ℝ in Ioc 0 1,
        t ^ (b - 1) * (1 - t) ^ (c - a - b - 1))) := by
  let s : Set ℝ := Ioc 0 1
  let F : Filter ℝ := 𝓝[Iio 1] 1
  let w : ℝ → ℝ := fun t => t ^ (b - 1) * (1 - t) ^ (c - a - b - 1)
  let k : ℝ → ℝ → ℝ := fun x t =>
    t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a)
  have hweight : Integrable w (volume.restrict s) := by
    simpa [w, s] using
      (realEulerBetaWeight_integrable b _ hb hδ).integrable
  have hxpos : ∀ᶠ x : ℝ in F, 0 < x := by
    exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (eventually_gt_nhds (show 0 < 1 by norm_num))
  have hxlt : ∀ᶠ x : ℝ in F, x < 1 := by
    exact eventually_mem_nhdsWithin
  have hxrange : ∀ᶠ x : ℝ in F, x ∈ Ioc 0 1 := by
    filter_upwards [hxpos, hxlt] with x hxp hxl
    exact ⟨hxp, hxl.le⟩
  have hmeas : ∀ᶠ x : ℝ in F,
      AEStronglyMeasurable (k x) (volume.restrict s) := by
    filter_upwards [hxrange] with x hx
    exact (by fun_prop : Measurable (k x)).aestronglyMeasurable
  have hbound : ∀ᶠ x : ℝ in F, ∀ᵐ t ∂volume.restrict s,
      ‖k x t‖ ≤ w t := by
    filter_upwards [hxrange] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (volume.ae_ne 1)]
      with t ht htn
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 htn
    have hx1 : x ≤ 1 := hx.2
    have hbase0 : 0 < 1 - x * t := by nlinarith
    have hbase1 : 0 < 1 - t := by linarith
    have hbase : 1 - t ≤ 1 - x * t := by nlinarith
    have hpow : (1 - x * t) ^ (-a) ≤ (1 - t) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos hbase1 hbase (by linarith)
    have hfactor : 0 < t ^ (b - 1) * (1 - t) ^ (c - b - 1) := by
      positivity
    have hrewrite : (1 - t) ^ (c - b - 1) * (1 - t) ^ (-a) =
        (1 - t) ^ (c - a - b - 1) := by
      rw [← Real.rpow_add hbase1]
      congr 1
      ring_nf
    simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ k x t), k, w]
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hpow (le_of_lt hfactor)) ?_
    rw [mul_assoc, hrewrite]
  have hlim : ∀ᵐ t ∂volume.restrict s,
      Tendsto (k · t) F (𝓝 (w t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (volume.ae_ne 1)] with t ht htn
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 htn
    have hbase : Tendsto (1 - · * t) F (𝓝 (1 - t)) := by
      have hid : Tendsto id F (𝓝 1) := by
        exact tendsto_id.mono_left nhdsWithin_le_nhds
      have hmul : Tendsto (· * t) F (𝓝 (1 * t)) :=
        hid.mul_const t
      simpa using tendsto_const_nhds.sub hmul
    have hpow : Tendsto (fun x => (1 - x * t) ^ (-a)) F
        (𝓝 ((1 - t) ^ (-a))) := by
      have hcont : ContinuousAt (fun p => p.1 ^ p.2) (1 - t, -a) :=
        Real.continuousAt_rpow _
          (Or.inl (ne_of_gt (by linarith)))
      have hp : Tendsto (fun x => (1 - x * t, -a)) F (𝓝 (1 - t, -a)) :=
        hbase.prodMk_nhds tendsto_const_nhds
      simpa [Function.comp_def] using hcont.tendsto.comp hp
    have hconst : Tendsto (fun _ => t ^ (b - 1) * (1 - t) ^ (c - b - 1))
        F (𝓝 (t ^ (b - 1) * (1 - t) ^ (c - b - 1))) := tendsto_const_nhds
    have hmul := hconst.mul hpow
    have hrewrite :
        t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - t) ^ (-a) = w t := by
      simp only [w, mul_assoc, ← Real.rpow_add (by linarith : 0 < 1 - t)]
      congr 1
      ring_nf
    simpa [k, Function.comp_def, hrewrite] using hmul
  have hdc := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (F := k)
    w hmeas hbound hweight hlim
  assumption

/-- The limiting Euler density is the real beta integral, hence the classical Gamma ratio. -/
theorem realEulerBetaIntegral_eq_gamma_ratio (p q : ℝ)
    (hp : 0 < p) (hq : 0 < q) :
    (∫ t : ℝ in Ioc 0 1, t ^ (p - 1) * (1 - t) ^ (q - 1)) =
      Real.Gamma p * Real.Gamma q / Real.Gamma (p + q) := by
  have hβ := Complex.betaIntegral_eq_Gamma_mul_div
    (p : ℂ) (q : ℂ) (by simp [Complex.ofReal_re]; linarith)
      (by simp [Complex.ofReal_re]; linarith)
  rw [betaIntegral_ofReal] at hβ
  apply Complex.ofReal_injective
  have hβ' := hβ
  rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal] at hβ'
  simpa using hβ'

/-- After division by the Euler beta normalization, the real Euler kernel has the classical Gauss
endpoint value. This is the scalar limit needed by the first connection coefficient. -/
theorem realGaussEulerKernelIntegral_tendsto_gauss_value (a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hδ : 0 < c - a - b) :
    Tendsto
      ((Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b))) *
          realGaussEulerKernelIntegral a b c ·)
      (𝓝[Iio 1] 1)
      (𝓝 (Real.Gamma c * Real.Gamma (c - a - b) /
        (Real.Gamma (c - a) * Real.Gamma (c - b)))) := by
  have hcb : 0 < c - b := by linarith
  have hca : 0 < c - a := by linarith
  have hΓb : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
  have hΓcb := Real.Gamma_pos_of_pos hcb
  have hΓca := Real.Gamma_pos_of_pos hca
  have hβ := realEulerBetaIntegral_eq_gamma_ratio b _ hb hδ
  have hratio :
      (Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b))) *
        (∫ t : ℝ in Ioc 0 1, t ^ (b - 1) * (1 - t) ^ (c - a - b - 1)) =
          Real.Gamma c * Real.Gamma (c - a - b) /
            (Real.Gamma (c - a) * Real.Gamma (c - b)) := by
    conv_lhs => arg 2; equals Real.Gamma b * Real.Gamma (c - a - b) / Real.Gamma (c - a) =>
      grind
    field_simp [hΓb.ne', hΓcb.ne', hΓca.ne']
  have hscaled : Tendsto
      ((Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b))) *
          realGaussEulerKernelIntegral a b c ·)
      (𝓝[Iio 1] 1)
      (𝓝 ((Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b))) *
        (∫ t : ℝ in Ioc 0 1,
          t ^ (b - 1) * (1 - t) ^ (c - a - b - 1)))) := by
    exact tendsto_const_nhds.mul (realGaussEulerKernelIntegral_tendsto_one a b c ha hb hδ)
  rwa [← hratio]

/-! A continuous path on a compact interval admits a finite equal subdivision with small image
increments. This is the compactness step for disk-chain continuation. -/

theorem exists_path_subdivision {γ : ℝ → ℂ}
    (hγ : ContinuousOn γ (Icc 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧
      ∀ i : ℕ, i < N →
        dist (γ (i / N))
          (γ (((i + 1 : ℕ) : ℝ) / N)) < ε ∧
        ∀ t ∈ Icc ((i : ℝ) / (N : ℝ)) (((i + 1 : ℕ) : ℝ) / (N : ℝ)),
          dist (γ t) (γ ((i : ℝ) / (N : ℝ))) < ε := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous hγ
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, hclose⟩ := hu ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let N := n + 1
  have hNnat := Nat.succ_pos n
  have hN : (0 : ℝ) < N := by exact_mod_cast hNnat
  have hgap : 1 / N < δ := by simpa [N] using hn
  refine ⟨N, hNnat, ?_⟩
  intro i hi
  have hi0 : (0 : ℝ) ≤ i / N := by positivity
  have hi1 : (i : ℝ) / N ≤ 1 := by
    apply (div_le_one hN).2
    exact_mod_cast (Nat.le_of_lt hi)
  have hiNext0 : 0 ≤ ((i + 1 : ℕ) : ℝ) / N := by positivity
  have hiNext1 : ((i + 1 : ℕ) : ℝ) / N ≤ 1 := by
    apply (div_le_one hN).2
    exact_mod_cast (Nat.succ_le_iff.mpr hi)
  have htime : dist ((i : ℝ) / (N : ℝ)) (((i + 1 : ℕ) : ℝ) / (N : ℝ)) < δ := by
    rw [Real.dist_eq]
    have hdiff :
        ((i + 1 : ℕ) : ℝ) / N - i / N = 1 / N := by
      rw [Nat.cast_add, Nat.cast_one]
      ring
    conv_lhs => rhs; equals -(1 / N) => linarith
    rw [abs_neg, abs_of_pos (one_div_pos.mpr hN)]
    exact hgap
  refine ⟨?_, ?_⟩
  · exact hclose _ ⟨hi0, hi1⟩ _ ⟨hiNext0, hiNext1⟩ htime
  · intro t ht
    have hleft : (i : ℝ) / N ∈ Icc 0 1 := ⟨hi0, hi1⟩
    have hright : ((i + 1 : ℕ) : ℝ) / N ∈ Icc 0 1 :=
      ⟨hiNext0, hiNext1⟩
    have hinterval : dist t (i / N) ≤
        (((i + 1 : ℕ) : ℝ) / N) - i / N := by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    have htime' : dist t (i / N) < δ := by
      conv at hinterval => rhs; equals 1 / N =>
        rw [Nat.cast_add, Nat.cast_one]
        ring
      exact hinterval.trans_lt hgap
    simpa [dist_comm] using
      hclose _ ⟨hi0, hi1⟩ t ⟨le_trans hleft.1 ht.1, le_trans ht.2 hright.2⟩ (by simpa [dist_comm] using htime')

/-- Every parameter lies in a member of a fixed equal subdivision. The selected index is the
right-hand interval at an interior subdivision point, leaving only the terminal point in the
last interval's right boundary. -/
theorem exists_equal_subdivision_interval (N : ℕ) (hN : 0 < N)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∃ i : ℕ, i < N ∧
      i / N ≤ t ∧
      t ≤ ((i + 1 : ℕ) : ℝ) / (N : ℝ) ∧
      (t < ((i + 1 : ℕ) : ℝ) / (N : ℝ) ∨ t = 1) := by
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  let x := N * t
  have hxupper : x ≤ N := by
    dsimp [x]
    nlinarith [ht.2]
  let q := Nat.floor x
  have hqle : q ≤ x := by
    exact Nat.floor_le (by
      dsimp [x]
      exact mul_nonneg (by positivity) ht.1)
  have hqN : q ≤ N := by
    exact_mod_cast hqle.trans hxupper
  let i : ℕ := min q (N - 1)
  have hiN : i < N := by
    omega
  have hix : i ≤ x := by
    exact (Nat.cast_le.mpr (Nat.min_le_left q _)).trans hqle
  have hxupper' : x ≤ (i + 1 : ℕ) := by
    by_cases hqLt : q < N
    · have hiq : i = q := by
        dsimp [i]
        omega
      rw [hiq]
      have hstrict : x < (q + 1 : ℕ) := by
        simpa using Nat.lt_floor_add_one x
      exact hstrict.le
    · have hqEq : q = N := by omega
      rw [show i = N - 1 by
        dsimp [i]
        omega]
      conv_rhs => rhs; equals N => omega
      exact_mod_cast hxupper
  refine ⟨i, hiN, (by
    apply (div_le_iff₀ hNreal).2
    simpa [x, mul_comm] using hix), (by
    apply (le_div_iff₀ hNreal).2
    simpa [x, mul_comm] using hxupper'), ?_⟩
  by_cases hqLt : q < N
  · have hiq : i = q := by
      dsimp [i]
      omega
    have hstrict : x < (q + 1 : ℕ) := by
      simpa using Nat.lt_floor_add_one x
    have hstrict' : t < (q + 1 : ℕ) / N := by
      apply (lt_div_iff₀ hNreal).2
      simpa [x, mul_comm] using hstrict
    left
    simpa [hiq] using hstrict'
  · have hqEq : q = N := by omega
    have hxEq : x = N := le_antisymm hxupper (by
      simpa [q, hqEq] using hqle)
    have htEq : t = 1 := by
      dsimp [x] at hxEq
      nlinarith [hNreal]
    exact Or.inr htEq

end DOZZ.Proofs
