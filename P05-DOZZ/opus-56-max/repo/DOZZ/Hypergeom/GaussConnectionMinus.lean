module

public import DOZZ.Hypergeom.ODE.ConnectionEulerTransform
public import DOZZ.Hypergeom.ConnectionDiagonalCoefficients
public import DOZZ.Hypergeom.ODE.ConnectionAnalyticContinuation
public import DOZZ.Hypergeom.ODE.PathContinuation
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Hypergeom.Planar.DerivativeIntegrable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import DOZZ.Hypergeom.ODE.PathLift
public import DOZZ.Hypergeom.ODE.LiftUniqueness
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public noncomputable section

open MeasureTheory Filter Topology

namespace DOZZ.Proofs

/-- A three-term relation between power series coefficients gives one between the sums. -/
theorem hasSum_contiguous {u v w : ℕ → ℂ} {z U V : ℂ} (hu : HasSum (fun n => u n * z ^ n) U) (hv : HasSum (fun n => v n * z ^ n) V) (k : ℂ)
    (h0 : w 0 = u 0) (h : ∀ n, w (n + 1) = u (n + 1) + k * v n) : HasSum (fun n => w n * z ^ n) (U + k * z * V) := by
  refine (hasSum_nat_add_iff' 1).1 ?_
  convert ((hasSum_nat_add_iff' 1).2 hu).add (hv.mul_left (k * z)) using 1
  · ext n
    rw [h]
    ring
  · simp [h0]
    ring

theorem ascPochhammer_succ_eval' (x : ℂ) (n : ℕ) : (ascPochhammer ℂ (n + 1)).eval x = x * (ascPochhammer ℂ n).eval (x + 1) := by
  simp [ascPochhammer_succ_left]

theorem ascPochhammer_eval_ne_zero {c : ℂ} (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (n : ℕ) : (ascPochhammer ℂ n).eval c ≠ 0 := fun h => by
  obtain ⟨k, -, hk⟩ := (ascPochhammer_eval_eq_zero_iff n c).1 h
  exact hc k (by linear_combination hk)

theorem add_one_ne_neg_nat {c : ℂ} (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (n : ℕ) : c + 1 ≠ -(n : ℂ) :=
  fun h => hc (n + 1) (by push_cast; linear_combination h)

/-- Lowering the denominator parameter of the Gauss series. -/
theorem gaussCoefficient_lower_c (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (n : ℕ) : ordinaryHypergeometricCoefficient a b c (n + 1) =
    ordinaryHypergeometricCoefficient a b (c + 1) (n + 1) + a * b / (c * (c + 1)) * ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1 + 1) n := by
  have hc1 := add_one_ne_neg_nat hc
  have h0 := ascPochhammer_eval_ne_zero (add_one_ne_neg_nat hc1) n
  have h1 : c ≠ 0 := by simpa using hc 0
  have h2 : c + 1 ≠ 0 := by simpa using hc1 0
  have h3 : c + 1 + n ≠ 0 := fun h => hc1 n (eq_neg_of_add_eq_zero_left h)
  have h4 : (ascPochhammer ℂ n).eval (c + 1) = (c + 1) * (ascPochhammer ℂ n).eval (c + 1 + 1) / (c + 1 + n) := by
    rw [eq_div_iff h3, ← ascPochhammer_succ_eval, ascPochhammer_succ_eval']
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval', h4, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp
  ring

/-- Lowering a numerator parameter of the Gauss series. -/
theorem gaussCoefficient_lower_b (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (n : ℕ) : ordinaryHypergeometricCoefficient a b c (n + 1) =
    ordinaryHypergeometricCoefficient a (b + 1) c (n + 1) + -a / c * ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) n := by
  have h0 := ascPochhammer_eval_ne_zero (add_one_ne_neg_nat hc) n
  have h1 : c ≠ 0 := by simpa using hc 0
  have h4 := ascPochhammer_succ_eval n (b + 1)
  rw [ascPochhammer_succ_eval'] at h4
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval', h4, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp
  ring

theorem one_sub_mul_mem_slitPlane {z : ℂ} (hz : z ∈ gaussSlitPlane) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    1 - z * t ∈ Complex.slitPlane := by
  obtain ⟨h0, h1⟩ := ht
  simp only [gaussSlitPlane, Set.mem_ofPred_eq, Complex.mem_slitPlane_iff] at *
  simp
  rcases h0.eq_or_lt with rfl | h0
  · simp
  · rcases hz with h | h
    · exact .inr ⟨h, h0.ne'⟩
    · left
      nlinarith

theorem betaIntegrand_integrable {b c : ℂ} (hb : 0 < b.re) (hc : 0 < c.re) : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (b - 1) * (1 - t : ℂ) ^ (c - 1)) (Set.Icc 0 1) :=
  (integrableOn_Icc_iff_integrableOn_Ioc (by simp)).2 ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (Complex.betaIntegral_convergent hb hc))

/-- Euler's integral for the Gauss series. -/
theorem gauss_euler_hasSum (a : ℂ) {b c : ℂ} (hb : 0 < b.re) (hcb : 0 < (c - b).re) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => ordinaryHypergeometricCoefficient a b c n * z ^ n)
      ((Complex.betaIntegral b (c - b))⁻¹ * ∫ t in Set.Icc (0 : ℝ) 1, (t : ℂ) ^ (b - 1) * (1 - t : ℂ) ^ (c - b - 1) * (1 - z * t) ^ (-a)) := by
  let w (t : ℝ) : ℂ := (t : ℂ) ^ (b - 1) * (1 - t : ℂ) ^ (c - b - 1)
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 1)
  have hw : Integrable w μ := betaIntegrand_integrable hb hcb
  have hI : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  let k (n : ℕ) : ℂ := Ring.choose (a + n - 1) n
  have hs t (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasSum (fun n => k n * (z * t) ^ n) ((1 - z * t) ^ (-a)) := by
    have hzt : ‖z * t‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      nlinarith [norm_nonneg z, ht.2]
    simpa [Complex.cpow_neg, k, mul_comm] using (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero a).hasSum (y := z * t) (by rwa [mem_eball_zero_iff, ← ofReal_norm, ENNReal.ofReal_lt_one])
  have hsum : Summable fun n => ‖k n‖ * ‖z‖ ^ n := by
    simpa using (FormalMultilinearSeries.ofScalars ℂ k).summable_norm_mul_pow (r := ‖z‖₊) (lt_of_lt_of_le (by exact_mod_cast hz) (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero a).r_le)
  have hbeta n : ∫ t, w t * (k n * (z * t) ^ n) ∂μ = k n * z ^ n * Complex.betaIntegral (b + n) (c - b) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul, integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    simp only [w, show b + n - 1 = b - 1 + n by ring, Complex.cpow_add _ _ this, Complex.cpow_natCast, mul_pow]
    ring
  have h := hasSum_integral_of_summable_integral_norm (F := fun n t => w t * (k n * (z * t) ^ n)) (fun n => IntegrableOn.mul_continuousOn hw (by fun_prop) isCompact_Icc) (Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hsum.mul_right (∫ t, ‖w t‖ ∂μ)))
  · convert h.mul_left (Complex.betaIntegral b (c - b))⁻¹ using 1
    · ext n
      have hne {x : ℂ} (hx : 0 < x.re) (m : ℕ) : x ≠ -m := fun h => by simp [h] at hx; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      have hc : 0 < c.re := by simp at hcb; linarith
      have := Complex.Gamma_ne_zero_of_re_pos hb
      have := Complex.Gamma_ne_zero_of_re_pos hc
      have := Complex.Gamma_ne_zero_of_re_pos hcb
      have : (n.factorial : ℂ) ≠ 0 := mod_cast n.factorial_ne_zero
      rw [hbeta, Complex.betaIntegral_eq_Gamma_mul_div b _ hb hcb, Complex.betaIntegral_eq_Gamma_mul_div (b + n) _ (by simp; positivity) hcb,
        show b + n + (c - b) = c + n by ring, show b + (c - b) = c by ring, ordinaryHypergeometricCoefficient,
        ← Complex.Gamma_add_nat_div_Gamma_eq b (hne hb), ← Complex.Gamma_add_nat_div_Gamma_eq c (hne hc),
        ← Polynomial.ascPochhammer_smeval_eq_eval, ← Ring.factorial_nsmul_multichoose_eq_ascPochhammer, Ring.multichoose_eq]
      simp only [k, nsmul_eq_mul]
      field_simp
    · exact congrArg _ (integral_congr_ae (hI.mono fun t ht => by
        dsimp only
        rw [tsum_mul_left, (hs t ht).tsum_eq]))
  · rw [← integral_const_mul]
    refine integral_mono_ae ?_ (hw.norm.const_mul _) (hI.mono fun t ht => ?_)
    · exact (IntegrableOn.mul_continuousOn hw (by fun_prop) isCompact_Icc).norm
    · have := norm_nonneg (w t)
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1]
      rw [mul_comm]
      gcongr
      · exact mul_nonneg (norm_nonneg z) ht.1
      · exact mul_le_of_le_one_right (norm_nonneg z) ht.2

/-- The power series with coefficients `u` continues holomorphically to the principal slit plane. -/
def SlitContinuable (u : ℕ → ℂ) : Prop :=
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F gaussSlitPlane ∧ ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => u n * z ^ n) (F z)

theorem SlitContinuable.combine {u v w : ℕ → ℂ} (hu : SlitContinuable u) (hv : SlitContinuable v) (k : ℂ)
    (h0 : w 0 = u 0) (h : ∀ n, w (n + 1) = u (n + 1) + k * v n) : SlitContinuable w := by
  obtain ⟨F, hF, hFs⟩ := hu
  obtain ⟨G, hG, hGs⟩ := hv
  exact ⟨fun z => F z + k * z * G z, by fun_prop, fun z hz => hasSum_contiguous (hFs z hz) (hGs z hz) k h0 h⟩

/-- Euler's integral continues the Gauss series when `0 < re b < re c`. -/
theorem slitContinuable_euler (a : ℂ) {b c : ℂ} (hb : 0 < b.re) (hcb : 0 < (c - b).re) :
    SlitContinuable (ordinaryHypergeometricCoefficient a b c) := by
  refine ⟨_, fun z₀ hz₀ => ?_, fun z hz => gauss_euler_hasSum a hb hcb hz⟩
  let w (t : ℝ) : ℂ := (t : ℂ) ^ (b - 1) * (1 - t : ℂ) ^ (c - b - 1)
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 1)
  have hw : Integrable w μ := betaIntegrand_integrable hb hcb
  have hI : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have ho : IsOpen gaussSlitPlane := (isOpen_ne_fun Complex.continuous_im continuous_const).union (isOpen_lt Complex.continuous_re continuous_const)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (ho.mem_nhds hz₀)
  have hcont (e : ℂ) : ContinuousOn (fun p : ℂ × ℝ => (1 - p.1 * p.2) ^ e) (Metric.closedBall z₀ r ×ˢ Set.Icc 0 1) :=
    ContinuousOn.cpow_const (by fun_prop) fun p hp => one_sub_mul_mem_slitPlane (hball hp.1) hp.2
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z₀ r).prod isCompact_Icc).exists_bound_of_continuousOn
    (((by fun_prop : Continuous fun p : ℂ × ℝ => a * p.2).continuousOn).mul (hcont (-a - 1)))
  refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun z t => w t * (1 - z * t) ^ (-a)) (F' := fun z t => w t * (a * t * (1 - z * t) ^ (-a - 1))) (bound := fun t => ‖w t‖ * C) (Metric.closedBall_mem_nhds z₀ hr) (.of_forall fun z => hw.1.mul (Measurable.aestronglyMeasurable (by fun_prop))) ?_ (hw.1.mul (Measurable.aestronglyMeasurable (by fun_prop))) ?_ (hw.norm.mul_const C) ?_).2.differentiableAt.const_mul _).differentiableWithinAt
  · exact IntegrableOn.mul_continuousOn hw ((hcont (-a)).comp (f := fun t : ℝ => (z₀, t)) (by fun_prop) fun t ht => ⟨Metric.mem_closedBall_self hr.le, ht⟩) isCompact_Icc
  · filter_upwards [hI] with t ht z hz
    rw [norm_mul]
    gcongr
    exact hC (z, t) ⟨hz, ht⟩
  · filter_upwards [hI] with t ht z hz
    convert (((hasDerivAt_mul_const (t : ℂ)).const_sub 1).cpow_const (c := -a) (one_sub_mul_mem_slitPlane (hball hz) ht)).const_mul (w t) using 1
    ring

/-- The ordinary-series germ extends to the principal slit plane for every admissible `c`. -/
theorem gauss_hypergeometric_exists :
    ∃ H : ℂ → ℂ → ℂ → ℂ → ℂ, IsGaussHypergeometricFamily H := by
  have h (k : ℕ) : ∀ a b c : ℂ, (∀ n : ℕ, c ≠ -n) → 0 < b.re → -(k : ℝ) < (c - b).re →
      SlitContinuable (ordinaryHypergeometricCoefficient a b c) := by
    induction k with
    | zero => exact fun a b c hc hb h => slitContinuable_euler a hb (by simpa using h)
    | succ k ih =>
      intro a b c hc hb h
      refine (ih a b (c + 1) (add_one_ne_neg_nat hc) hb (by simp at *; linarith)).combine (ih (a + 1) (b + 1) (c + 1 + 1) (add_one_ne_neg_nat (add_one_ne_neg_nat hc)) (by simp; linarith) (by simp at *; linarith)) (a * b / (c * (c + 1))) (by simp [ordinaryHypergeometricCoefficient]) (gaussCoefficient_lower_c a b hc)
  have h' (k : ℕ) : ∀ a b c : ℂ, (∀ n : ℕ, c ≠ -n) → -(k : ℝ) < b.re →
      SlitContinuable (ordinaryHypergeometricCoefficient a b c) := by
    induction k with
    | zero =>
      intro a b c hc hb
      obtain ⟨k, hk⟩ := exists_nat_gt (-(c - b).re)
      exact h k a b c hc (by simpa using hb) (by linarith)
    | succ k ih =>
      intro a b c hc hb
      refine (ih a (b + 1) c hc (by simp at *; linarith)).combine (ih (a + 1) (b + 1) (c + 1) (add_one_ne_neg_nat hc) (by simp at *; linarith)) (-a / c) (by simp [ordinaryHypergeometricCoefficient]) (gaussCoefficient_lower_b a b hc)
  have h'' a b c (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) : ∃ F, IsGaussHypergeometric a b c F := by
    obtain ⟨k, hk⟩ := exists_nat_gt (-b.re)
    obtain ⟨F, hF, hs⟩ := h' k a b c hc (by linarith)
    refine ⟨F, hF, fun z hz => ?_⟩
    rw [ordinaryHypergeometric_eq_tsum]
    exact (hs z hz).tsum_eq.symm
  choose! H hH using h''
  exact ⟨H, hH⟩

/-- Differentiating the Gauss series shifts all parameters. -/
theorem gaussCoefficient_deriv (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (n : ℕ) :
    ((n + 1 : ℕ) : ℂ) * ordinaryHypergeometricCoefficient a b c (n + 1) = a * b / c * ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) n := by
  have h0 := ascPochhammer_eval_ne_zero (add_one_ne_neg_nat hc) n
  have h1 : c ≠ 0 := by simpa using hc 0
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval', Nat.factorial_succ, Nat.cast_mul]
  field_simp

/-- The first connection coefficient. -/
def gaussConnectionCoefficient (a b c : ℂ) : ℂ :=
  Complex.Gamma c * Complex.Gamma (c - a - b) * (Complex.Gamma (c - a))⁻¹ * (Complex.Gamma (c - b))⁻¹

variable {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H) (a b : ℂ) {c z : ℂ}

include hH

theorem gauss_family_hasSum (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (hz : ‖z‖ < 1) :
    HasSum (fun n => ordinaryHypergeometricCoefficient a b c n * z ^ n) (H a b c z) := by
  rw [(hH a b c hc).2 z hz]
  simpa [gaussSeriesAtZero, ordinaryHypergeometricSeries, mul_comm] using (hasFPowerSeriesOnBall_ordinaryHypergeometric a b c hc).hasSum (y := z)
    (by rwa [mem_eball_zero_iff, ← ofReal_norm, ENNReal.ofReal_lt_one])

theorem gauss_family_lower_c (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (hz : ‖z‖ < 1) :
    H a b c z = H a b (c + 1) z + a * b / (c * (c + 1)) * z * H (a + 1) (b + 1) (c + 1 + 1) z :=
  (gauss_family_hasSum hH a b hc hz).unique (hasSum_contiguous (gauss_family_hasSum hH a b (add_one_ne_neg_nat hc) hz)
    (gauss_family_hasSum hH _ _ (add_one_ne_neg_nat (add_one_ne_neg_nat hc)) hz) _ (by simp [ordinaryHypergeometricCoefficient]) (gaussCoefficient_lower_c a b hc))

theorem gauss_family_lower_b (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (hz : ‖z‖ < 1) :
    H a b c z = H a (b + 1) c z + -a / c * z * H (a + 1) (b + 1) (c + 1) z :=
  (gauss_family_hasSum hH a b hc hz).unique (hasSum_contiguous (gauss_family_hasSum hH a _ hc hz)
    (gauss_family_hasSum hH _ _ (add_one_ne_neg_nat hc) hz) _ (by simp [ordinaryHypergeometricCoefficient]) (gaussCoefficient_lower_b a b hc))

theorem gauss_family_raise_c (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (hz : ‖z‖ < 1) :
    (c - a) * (c - b) / c * H a b (c + 1) z = (c - a - b) * H a b c z + a * b / c * (1 - z) * H (a + 1) (b + 1) (c + 1) z := by
  have h1 := gauss_family_hasSum hH a b hc hz
  have h2 := gauss_family_hasSum hH (a + 1) (b + 1) (add_one_ne_neg_nat hc) hz
  have h3 := gauss_family_hasSum hH a b (add_one_ne_neg_nat hc) hz
  have h4 := hasSum_contiguous (w := fun n => (c - a) * (c - b) / c * ordinaryHypergeometricCoefficient a b (c + 1) n)
    (u := fun n => (c - a - b) * ordinaryHypergeometricCoefficient a b c n + a * b / c * ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) n)
    (by simpa only [add_mul, mul_assoc] using (h1.mul_left (c - a - b)).add (h2.mul_left (a * b / c))) h2 (-(a * b / c)) ?_ fun n => ?_
  · refine ((h3.mul_left ((c - a) * (c - b) / c)).unique (by simpa only [mul_assoc] using h4)).trans (by ring)
  · have : c ≠ 0 := by simpa using hc 0
    simp [ordinaryHypergeometricCoefficient]
    field_simp
    ring
  · have h0 := ascPochhammer_eval_ne_zero (add_one_ne_neg_nat hc) n
    have h5 : c ≠ 0 := by simpa using hc 0
    have h6 : c + 1 + n ≠ 0 := fun h => add_one_ne_neg_nat hc n (eq_neg_of_add_eq_zero_left h)
    simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval n (c + 1), ascPochhammer_succ_eval n (a + 1), ascPochhammer_succ_eval n (b + 1), ascPochhammer_succ_eval' a, ascPochhammer_succ_eval' b, ascPochhammer_succ_eval' c, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp
    ring

theorem gauss_family_lower_all (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (hz : ‖z‖ < 1) :
    c * H a b c z = (1 - z) * (c * H (a + 1) (b + 1) (c + 1) z + z * ((a + 1) * (b + 1) / (c + 1) * H (a + 1 + 1) (b + 1 + 1) (c + 1 + 1) z)) -
      (a + b - c + 1) * z * H (a + 1) (b + 1) (c + 1) z := by
  have hc1 := add_one_ne_neg_nat hc
  have h1 := gauss_family_hasSum hH a b hc hz
  have h2 := gauss_family_hasSum hH (a + 1) (b + 1) hc1 hz
  have h3 := gauss_family_hasSum hH (a + 1 + 1) (b + 1 + 1) (add_one_ne_neg_nat hc1) hz
  obtain ⟨v, hv⟩ : ∃ v, v = ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) := ⟨_, rfl⟩
  rw [← hv] at h2
  have h4 : HasSum (fun n : ℕ => (n : ℂ) * v n * z ^ n) (0 + (a + 1) * (b + 1) / (c + 1) * z * H (a + 1 + 1) (b + 1 + 1) (c + 1 + 1) z) :=
    hasSum_contiguous (u := 0) (by simpa using hasSum_zero) h3 _ (by simp) fun n => by simpa [hv] using gaussCoefficient_deriv (a + 1) (b + 1) hc1 n
  have h6 (x : ℂ) : HasSum (fun n : ℕ => (x * v n + n * v n) * z ^ n) (x * H (a + 1) (b + 1) (c + 1) z + (0 + (a + 1) * (b + 1) / (c + 1) * z * H (a + 1 + 1) (b + 1 + 1) (c + 1 + 1) z)) :=
    ((h2.mul_left x).add h4).congr_fun fun n => by ring
  have h5 := hasSum_contiguous (w := fun n => c * ordinaryHypergeometricCoefficient a b c n) (h6 c) (h6 (a + b + 1)) (-1) ?_ fun n => ?_
  · refine ((h1.mul_left c).unique (by simpa only [mul_assoc] using h5)).trans (by ring)
  · simp [hv, ordinaryHypergeometricCoefficient]
  · have h0 := ascPochhammer_eval_ne_zero hc1 n
    have h6 : c ≠ 0 := by simpa using hc 0
    have h7 : c + 1 + n ≠ 0 := fun h => hc1 n (eq_neg_of_add_eq_zero_left h)
    simp only [hv, ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval n (c + 1), ascPochhammer_succ_eval n (a + 1), ascPochhammer_succ_eval n (b + 1), ascPochhammer_succ_eval' a, ascPochhammer_succ_eval' b, ascPochhammer_succ_eval' c, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp
    ring

omit hH in
theorem gaussConnectionCoefficient_lower (hc : c ≠ 0) (hδ : c - a - b ≠ 0) :
    gaussConnectionCoefficient a b c = gaussConnectionCoefficient a b (c + 1) * (c - a) * (c - b) / (c * (c - a - b)) := by
  have h1 := Complex.Gamma_add_one c hc
  have h2 := Complex.Gamma_add_one _ hδ
  have h3 := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (c - a)
  have h4 := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (c - b)
  simp only [gaussConnectionCoefficient]
  rw [show c + 1 - a - b = c - a - b + 1 by ring, show c + 1 - a = c - a + 1 by ring, show c + 1 - b = c - b + 1 by ring, h1, h2, h3, h4]
  field_simp

/-- The first connection coefficient propagates from `c + 1` to `c`. -/
theorem gauss_connection_step (hc : ∀ n : ℤ, c ≠ (n : ℂ)) (hδ : ∀ n : ℤ, c - a - b ≠ (n : ℂ))
    (h : ∃ β, ∀ z ∈ gaussCutPlane, gaussFMinus H a b (c + 1) z = gaussConnectionCoefficient a b (c + 1) * gaussGMinus H a b (c + 1) z + β * gaussGPlus H a b (c + 1) z) :
    ∃ β, ∀ z ∈ gaussCutPlane, gaussFMinus H a b c z = gaussConnectionCoefficient a b c * gaussGMinus H a b c z + β * gaussGPlus H a b c z := by
  obtain ⟨β, h⟩ := h
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hδ0 : c - a - b ≠ 0 := by simpa using hδ 0
  have hc1 : ∀ n : ℕ, c ≠ -(n : ℂ) := fun n h => hc (-n) (by simpa using h)
  have he : ∀ n : ℕ, a + b - c ≠ -(n : ℂ) := fun n h => hδ n (by push_cast; linear_combination -h)
  have hd : ∀ n : ℕ, 1 + c - a - b ≠ -(n : ℂ) := fun n h => hδ (-n - 1) (by push_cast; linear_combination h)
  refine ⟨-(β * (1 + c - a - b) / c), ?_⟩
  have hmid : (1 / 2 : ℂ) ∈ gaussCutPlane := by norm_num [gaussCutPlane]
  refine ((gaussFMinus_differentiableOn_cutPlane hH a b c hc).analyticOnNhd gaussCutPlane_isOpen).eqOn_of_preconnected_of_eventuallyEq
    ((((gauss_local_basis_one a hH b hδ).1.const_mul _).add ((gauss_local_basis_one a hH b hδ).2.1.const_mul _)).analyticOnNhd gaussCutPlane_isOpen)
    (gaussCutPlane_starConvex.isPathConnected hmid).isConnected.isPreconnected hmid ?_
  filter_upwards [gaussCutPlane_isOpen.mem_nhds hmid, Metric.isOpen_ball.mem_nhds (show (1 / 2 : ℂ) ∈ Metric.ball 0 1 by norm_num),
    Metric.isOpen_ball.mem_nhds (show (1 / 2 : ℂ) ∈ Metric.ball 1 1 by norm_num [Complex.dist_eq])] with z hz h1 h2
  have hz1 := mem_ball_zero_iff.1 h1
  have hw1 : ‖1 - z‖ < 1 := by rwa [← dist_eq_norm, dist_comm]
  have hs := one_sub_mem_slitPlane_iff.2 (gaussCutPlane_subset_gaussSlitPlane hz)
  have hs0 := Complex.slitPlane_ne_zero hs
  have hs1 : HasDerivAt (fun w : ℂ => 1 - w) (-1) z := (hasDerivAt_id' z).const_sub 1
  have hp : (1 - z) ^ (c + 1 - a - b) = (1 - z) ^ (c - a - b) * (1 - z) := by
    rw [show c + 1 - a - b = c - a - b + 1 by ring, Complex.cpow_add _ _ hs0, Complex.cpow_one]
  have hp' : (1 - z) ^ (c - a + 1 - b) = (1 - z) ^ (c - a - b) * (1 - z) := by rw [← hp, show c - a + 1 - b = c + 1 - a - b by ring]
  have e1 : 1 + a + b - (c + 1) = a + b - c := by ring
  have e2 : 1 + (c + 1) - a - b = 1 + c - a - b + 1 := by ring
  have d1 := IsGaussHypergeometricFamily.hasDerivAt_unitDisk a hH b z hz1 (add_one_ne_neg_nat hc1)
  have d2 := (IsGaussHypergeometricFamily.hasDerivAt_unitDisk a hH b (1 - z) hw1 he).comp z hs1
  have d3 : HasDerivAt (fun w => (1 - w) ^ (c + 1 - a - b)) (-(c + 1 - a - b) * (1 - z) ^ (c - a - b)) z :=
    ((hasDerivAt_cpow_log hs (c + 1 - a - b)).comp z hs1).congr_deriv (by rw [hp]; field_simp)
  have d4 := (IsGaussHypergeometricFamily.hasDerivAt_unitDisk (c - b + 1) hH (c - a + 1) (1 - z) hw1 (add_one_ne_neg_nat hd)).comp z hs1
  have d6 := d1.unique (((d2.const_mul (gaussConnectionCoefficient a b (c + 1))).add ((d3.mul d4).const_mul β)).congr_of_eventuallyEq
    ((gaussCutPlane_isOpen.eventually_mem hz).mono fun w hw => (h w hw).trans (by
      simp only [gaussGMinus, gaussGPlus, e1, e2, show c + 1 - b = c - b + 1 by ring, show c + 1 - a = c - a + 1 by ring]
      rfl)))
  have h0 := h z hz
  have r1 : c * H a b c z = c * H a b (c + 1) z + z * (a * b / (c + 1) * H (a + 1) (b + 1) (c + 1 + 1) z) := by
    rw [gauss_family_lower_c hH a b hc1 hz1]
    field_simp
  have r2 := gauss_family_raise_c hH a b he hw1
  have r3 := gauss_family_lower_all hH (c - b) (c - a) hd hw1
  have he0 : a + b - c ≠ 0 := by simpa using he 0
  have hA : c * gaussConnectionCoefficient a b c = -gaussConnectionCoefficient a b (c + 1) * ((a + b - c - a) * (a + b - c - b) / (a + b - c)) := by
    rw [gaussConnectionCoefficient_lower a b hc0 hδ0, show c - a - b = -(a + b - c) by ring]
    field_simp
    ring
  simp only [gaussFMinus, gaussGMinus, gaussGPlus, e1, e2, hp', show c + 1 - b = c - b + 1 by ring, show c + 1 - a = c - a + 1 by ring, show 1 + a + b - c = a + b - c + 1 by ring] at h0 ⊢
  simp only [Function.comp_apply, hp] at d6
  have hβ : c * -(β * (1 + c - a - b) / c) = -(β * (1 + c - a - b)) := by field_simp
  refine mul_left_cancel₀ hc0 ?_
  rw [mul_add, ← mul_assoc c, ← mul_assoc c, hA, hβ]
  linear_combination r1 + c * h0 + z * d6 + gaussConnectionCoefficient a b (c + 1) * r2 + β * (1 - z) ^ (c - a - b) * r3

/-- Gauss's summation theorem in the range of Euler's integral. -/
theorem gauss_sum_euler (hb : 0 < b.re) (hcb : 0 < (c - b).re) (hδ : 0 < (c - a - b).re) :
    Tendsto (fun x : ℝ => H a b c x) (𝓝[<] 1) (𝓝 (gaussConnectionCoefficient a b c)) := by
  have hne {x : ℂ} (hx : 0 < x.re) (m : ℕ) : x ≠ -m := fun h => by simp [h] at hx; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hc : 0 < c.re := by simp at hcb; linarith
  have h1 := betaIntegrand_integrable hb hcb
  have h2 := betaIntegrand_integrable hb hδ
  have hae : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), t ∈ Set.Icc (0 : ℝ) 1 ∧ t ≠ 1 := (ae_restrict_mem measurableSet_Icc).and (ae_restrict_of_ae (Measure.ae_ne volume 1))
  have hw t (ht : t ∈ Set.Icc (0 : ℝ) 1 ∧ t ≠ 1) : (t : ℂ) ^ (b - 1) * (1 - t : ℂ) ^ (c - b - 1) * (1 - t : ℂ) ^ (-a) = (t : ℂ) ^ (b - 1) * (1 - t : ℂ) ^ (c - a - b - 1) := by
    have : (1 - t : ℂ) ≠ 0 := sub_ne_zero.2 (mod_cast ht.2.symm)
    rw [mul_assoc, ← Complex.cpow_add _ _ this]
    ring_nf
  have hlim : Tendsto (fun x : ℝ => ∫ t in Set.Icc (0 : ℝ) 1, (t : ℂ) ^ (b - 1) * (1 - t : ℂ) ^ (c - b - 1) * (1 - x * t : ℂ) ^ (-a)) (𝓝[<] 1)
      (𝓝 (∫ t in Set.Icc (0 : ℝ) 1, (t : ℂ) ^ (b - 1) * (1 - t : ℂ) ^ (c - a - b - 1))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖(t : ℂ) ^ (b - 1) * (1 - t : ℂ) ^ (c - b - 1)‖ + ‖(t : ℂ) ^ (b - 1) * (1 - t : ℂ) ^ (c - a - b - 1)‖)
      (.of_forall fun x => h1.1.mul (Measurable.aestronglyMeasurable (by fun_prop))) ?_ (h1.norm.add h2.norm) (hae.mono fun t ht => ?_)
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
      filter_upwards [hae] with t ht
      have h3 : 0 < 1 - t := sub_pos.2 (ht.1.2.lt_of_ne ht.2)
      have h4 : 1 - t ≤ 1 - x * t := by nlinarith [ht.1.1, hx.2]
      have h5 : 1 - x * t ≤ 1 := by nlinarith [ht.1.1, hx.1]
      rw [← hw t ht, norm_mul _ ((1 - t : ℂ) ^ (-a)), ← mul_one_add, norm_mul]
      gcongr
      rw [show (1 - x * t : ℂ) = ((1 - x * t : ℝ) : ℂ) by push_cast; ring, show (1 - t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos (h3.trans_le h4), Complex.norm_cpow_eq_rpow_re_of_pos h3]
      rcases le_total 0 (-a).re with h | h
      · exact (Real.rpow_le_one (h3.trans_le h4).le h5 h).trans (le_add_of_nonneg_right (by positivity))
      · exact (Real.rpow_le_rpow_of_nonpos h3 h4 h).trans (le_add_of_nonneg_left zero_le_one)
    · rw [← hw t ht]
      have h3 : (1 - (1 : ℝ) * t : ℂ) ∈ Complex.slitPlane := .inl (by simpa using ht.1.2.lt_of_ne ht.2)
      have h4 : ContinuousAt (fun x : ℝ => (1 - x * t : ℂ) ^ (-a)) 1 := ContinuousAt.cpow (by fun_prop) continuousAt_const h3
      simpa using (h4.tendsto.mono_left nhdsWithin_le_nhds).const_mul ((t : ℂ) ^ (b - 1) * (1 - t : ℂ) ^ (c - b - 1))
  have hB {x : ℂ} : ∫ t in Set.Icc (0 : ℝ) 1, (t : ℂ) ^ (b - 1) * (1 - t : ℂ) ^ (x - 1) = Complex.betaIntegral b x := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  have h3 := (hlim.const_mul (Complex.betaIntegral b (c - b))⁻¹).congr' (f₂ := fun x : ℝ => H a b c x) ?_
  · rw [hB, Complex.betaIntegral_eq_Gamma_mul_div b _ hb hδ, Complex.betaIntegral_eq_Gamma_mul_div b _ hb hcb, show b + (c - a - b) = c - a by ring, show b + (c - b) = c by ring] at h3
    convert h3 using 2
    have := Complex.Gamma_ne_zero_of_re_pos hb
    simp only [gaussConnectionCoefficient]
    field_simp
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    have hx : ‖(x : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hx.1.le]; exact hx.2
    exact (gauss_euler_hasSum a hb hcb hx).unique (gauss_family_hasSum hH a b (hne hc) hx)

/-- Gauss's summation theorem for all numerator parameters once `re c` is large. -/
theorem gauss_sum_of_large (k : ℕ) : ∀ a b c : ℂ, -(k : ℝ) < b.re → (k : ℝ) < (c - b).re → (k : ℝ) < (c - a - b).re →
    Tendsto (fun x : ℝ => H a b c x) (𝓝[<] 1) (𝓝 (gaussConnectionCoefficient a b c)) := by
  induction k with
  | zero => exact fun a b c hb hcb hδ => gauss_sum_euler hH a b (by simpa using hb) (by simpa using hcb) (by simpa using hδ)
  | succ k ih =>
    intro a b c hb hcb hδ
    simp only [Nat.cast_succ, Complex.sub_re] at hb hcb hδ
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have hc : ∀ n : ℕ, c ≠ -(n : ℂ) := fun n h => by simp [h] at hcb; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hc0 : c ≠ 0 := by simpa using hc 0
    have h1 := ih a (b + 1) c (by simp; linarith) (by simp; linarith) (by simp; linarith)
    have h2 := ih (a + 1) (b + 1) (c + 1) (by simp; linarith) (by simp; linarith) (by simp; linarith)
    have h3 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[<] 1) (𝓝 1) := (Complex.continuous_ofReal.tendsto' 1 1 (by simp)).mono_left nhdsWithin_le_nhds
    have h4 := (h1.add ((h3.const_mul (-a / c)).mul h2)).congr' (f₂ := fun x : ℝ => H a b c x) (by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
      exact (gauss_family_lower_b hH a b hc (by rw [Complex.norm_real, Real.norm_of_nonneg hx.1.le]; exact hx.2)).symm)
    convert h4 using 2
    have hδ1 : c - a - (b + 1) ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    have e1 := Complex.Gamma_add_one _ hδ1
    have e2 := Complex.Gamma_add_one c hc0
    have e3 := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (c - (b + 1))
    simp only [gaussConnectionCoefficient]
    rw [show c - a - b = c - a - (b + 1) + 1 by ring, show c + 1 - (a + 1) - (b + 1) = c - a - (b + 1) by ring, show c + 1 - (a + 1) = c - a by ring,
      show c + 1 - (b + 1) = c - (b + 1) + 1 by ring, show c - b = c - (b + 1) + 1 by ring, e1, e2, e3]
    field_simp
    ring

/-- The first coefficient of the connection formula at every nonresonant parameter. -/
theorem gauss_connection_first (hc : ∀ n : ℤ, c ≠ (n : ℂ)) (hδ : ∀ n : ℤ, c - a - b ≠ (n : ℂ)) :
    ∃ β, ∀ z ∈ gaussCutPlane, gaussFMinus H a b c z = gaussConnectionCoefficient a b c * gaussGMinus H a b c z + β * gaussGPlus H a b c z := by
  obtain ⟨k, hk⟩ := exists_nat_gt (-b.re)
  obtain ⟨N, hN⟩ := exists_nat_gt (k + |(c - b).re| + |(c - a - b).re|)
  have hN1 : (k : ℝ) < (c + N - b).re := by simp at *; linarith [neg_abs_le (c.re - b.re), abs_nonneg (c.re - a.re - b.re)]
  have hN2 : (k : ℝ) < (c + N - a - b).re := by simp at *; linarith [abs_nonneg (c.re - b.re), neg_abs_le (c.re - a.re - b.re)]
  clear hN
  induction N generalizing c with
  | succ N ih =>
    refine gauss_connection_step hH a b hc hδ (ih (c := c + 1) (fun n h => hc (n - 1) (by push_cast; linear_combination h)) (fun n h => hδ (n - 1) (by push_cast; linear_combination h)) ?_ ?_)
    · convert hN1 using 2
      push_cast
      ring
    · convert hN2 using 2
      push_cast
      ring
  | zero =>
    simp only [Nat.cast_zero, add_zero] at hN1 hN2
    have hc1 : ∀ n : ℕ, c ≠ -(n : ℂ) := fun n h => hc (-n) (by simpa using h)
    have he : ∀ n : ℕ, 1 + a + b - c ≠ -(n : ℂ) := fun n h => hδ (n + 1) (by push_cast; linear_combination -h)
    have hd : ∀ n : ℕ, 1 + c - a - b ≠ -(n : ℂ) := fun n h => hδ (-n - 1) (by push_cast; linear_combination h)
    obtain ⟨v, hv, -⟩ := (gauss_local_basis_one a hH b hδ).2.2.2 _ (gaussFMinus_differentiableOn_cutPlane hH a b c hc) (gauss_family_holomorphicOperator_eq_zero hH a b c hc1)
    have h1 : Tendsto (fun x : ℝ => (1 - x : ℂ)) (𝓝[<] 1) (𝓝 0) := ((by fun_prop : Continuous fun x : ℝ => (1 - x : ℂ)).tendsto' 1 0 (by simp)).mono_left nhdsWithin_le_nhds
    have h2 {a b c : ℂ} (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) : Tendsto (fun x : ℝ => H a b c (1 - x)) (𝓝[<] 1) (𝓝 1) := by
      have := ((hH a b c hc).1.differentiableAt (gaussSlitPlane_isOpen_for_basis.mem_nhds (by simp [gaussSlitPlane] : (0 : ℂ) ∈ _))).continuousAt.tendsto.comp h1
      rwa [gauss_family_zero hH a b c hc] at this
    have h3 : Tendsto (fun x : ℝ => (1 - x : ℂ) ^ (c - a - b)) (𝓝[<] 1) (𝓝 0) := by
      have h : 0 < (c - a - b).re := k.cast_nonneg.trans_lt hN2
      have := (Complex.continuousAt_cpow_const_of_re_pos (z := 0) (.inl le_rfl) h).tendsto.comp h1
      rwa [Complex.zero_cpow (fun h0 => by simp [h0] at h)] at this
    have h4 := ((h2 (a := a) (b := b) he).const_mul v.1).add ((h3.mul (h2 (a := c - b) (b := c - a) hd)).const_mul v.2)
    have h5 := tendsto_nhds_unique (gauss_sum_of_large hH k a b c (by linarith) hN1 hN2) (h4.congr' (by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
      exact (hv x (.inr (by simpa using hx))).symm))
    exact ⟨v.2, fun z hz => by simpa [h5] using hv z hz⟩

/-- Connection formula for the regular solution at zero. -/
theorem gauss_connection_minus {a b c : ℂ} (hc : ∀ n : ℤ, c ≠ (n : ℂ)) (hδ : ∀ n : ℤ, c - a - b ≠ (n : ℂ)) :
    ∀ z ∈ gaussCutPlane,
      gaussFMinus H a b c z =
        (Complex.Gamma c * Complex.Gamma (c - a - b) *
          (Complex.Gamma (c - a))⁻¹ * (Complex.Gamma (c - b))⁻¹) *
            gaussGMinus H a b c z +
        (Complex.Gamma c * Complex.Gamma (a + b - c) *
          (Complex.Gamma a)⁻¹ * (Complex.Gamma b)⁻¹) * gaussGPlus H a b c z := by
  have hc1 : ∀ n : ℕ, c ≠ -(n : ℂ) := fun n h => hc (-n) (by simpa using h)
  obtain ⟨β, h⟩ := gauss_connection_first hH a b hc hδ
  obtain ⟨β', h'⟩ := gauss_connection_first hH (c - b) (c - a) hc (fun n h => hδ (-n) (by push_cast; linear_combination -h))
  have key : ∀ z ∈ gaussCutPlane, gaussFMinus H a b c z = β' * gaussGMinus H a b c z + gaussConnectionCoefficient (c - b) (c - a) c * gaussGPlus H a b c z := by
    intro z hz
    have hs := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_iff.2 (gaussCutPlane_subset_gaussSlitPlane hz))
    have h0 := h' z hz
    have h1 : (1 - z) ^ (c - a - b) * (1 - z) ^ (c - (c - b) - (c - a)) = 1 := by
      rw [← Complex.cpow_add _ _ hs]
      ring_nf
      simp
    simp only [gaussFMinus, gaussGMinus, gaussGPlus] at h0 ⊢
    rw [gauss_euler_transform hH a b c hc1 z (gaussCutPlane_subset_gaussSlitPlane hz), h0, show c - (c - a) = a by ring, show c - (c - b) = b by ring,
      show 1 + (c - b) + (c - a) - c = 1 + c - a - b by ring, show 1 + c - (c - b) - (c - a) = 1 + a + b - c by ring]
    rw [show c - (c - b) = b by ring] at h1
    linear_combination β' * H a b (1 + a + b - c) (1 - z) * h1
  have hu := ((gauss_local_basis_one a hH b hδ).2.2.2 _ (gaussFMinus_differentiableOn_cutPlane hH a b c hc) (gauss_family_holomorphicOperator_eq_zero hH a b c hc1)).unique (y₁ := (_, _)) (y₂ := (_, _)) h key
  intro z hz
  rw [h z hz, (Prod.mk.inj hu).2]
  simp only [gaussConnectionCoefficient]
  rw [show c - (c - b) - (c - a) = a + b - c by ring, sub_sub_cancel, sub_sub_cancel]
  ring

/-- Connection formula for the powered solution at zero. -/
theorem gauss_connection_plus {a b c : ℂ} (hc : ∀ n : ℤ, c ≠ (n : ℂ)) (hδ : ∀ n : ℤ, c - a - b ≠ (n : ℂ)) :
    ∀ z ∈ gaussCutPlane,
      gaussFPlus H a b c z =
        (Complex.Gamma (2 - c) * Complex.Gamma (c - a - b) *
          (Complex.Gamma (1 - a))⁻¹ * (Complex.Gamma (1 - b))⁻¹) *
            gaussGMinus H a b c z +
        (Complex.Gamma (2 - c) * Complex.Gamma (a + b - c) *
          (Complex.Gamma (a - c + 1))⁻¹ * (Complex.Gamma (b - c + 1))⁻¹) *
            gaussGPlus H a b c z := by
  intro z hz
  have h := gauss_connection_minus hH (a := a - c + 1) (b := b - c + 1) (c := 2 - c) (fun n h => hc (2 - n) (by push_cast; linear_combination -h)) (fun n h => hδ n (by linear_combination h)) z hz
  have hw := gaussCutPlane_subset_gaussSlitPlane (one_sub_gaussCutPlane_subset_gaussCutPlane hz)
  have he : ∀ n : ℕ, 1 + a + b - c ≠ -(n : ℂ) := fun n h => hδ (n + 1) (by push_cast; linear_combination -h)
  have hd : ∀ n : ℕ, 1 + c - a - b ≠ -(n : ℂ) := fun n h => hδ (-n - 1) (by push_cast; linear_combination h)
  have e1 := gauss_euler_transform hH a b _ he _ hw
  have e2 := gauss_euler_transform hH (c - b) (c - a) _ hd _ hw
  rw [sub_sub_cancel] at e1 e2
  simp only [gaussFMinus, gaussFPlus, gaussGMinus, gaussGPlus] at h ⊢
  rw [h, e1, e2, show 1 + a + b - c - a - b = 1 - c by ring, show 1 + c - a - b - (c - b) - (c - a) = 1 - c by ring, show 1 + a + b - c - b = a - c + 1 by ring, show 1 + a + b - c - a = b - c + 1 by ring,
    show 1 + c - a - b - (c - a) = 1 - b by ring, show 1 + c - a - b - (c - b) = 1 - a by ring, show 2 - c - (a - c + 1) - (b - c + 1) = c - a - b by ring, show 2 - c - (a - c + 1) = 1 - a by ring, show 2 - c - (b - c + 1) = 1 - b by ring,
    show a - c + 1 + (b - c + 1) - (2 - c) = a + b - c by ring, show 1 + (a - c + 1) + (b - c + 1) - (2 - c) = 1 + a + b - c by ring, show 1 + (2 - c) - (a - c + 1) - (b - c + 1) = 1 + c - a - b by ring]
  ring

omit hH in
/-- Determinant of the connection matrix of `gauss_connection_minus/plus`, corrected as in erratum K1
(see docs/ERRATA-AND-DEVIATIONS.md), as the quotient of the two Wronskians. -/
theorem gauss_connection_det (c : ℂ) (hc : ∀ n : ℤ, c ≠ (n : ℂ)) (hδ : ∀ n : ℤ, c - a - b ≠ (n : ℂ)) :
    (Complex.Gamma c * Complex.Gamma (c - a - b) *
        (Complex.Gamma (c - a))⁻¹ * (Complex.Gamma (c - b))⁻¹) *
      (Complex.Gamma (2 - c) * Complex.Gamma (a + b - c) *
        (Complex.Gamma (a - c + 1))⁻¹ * (Complex.Gamma (b - c + 1))⁻¹) -
      (Complex.Gamma c * Complex.Gamma (a + b - c) *
        (Complex.Gamma a)⁻¹ * (Complex.Gamma b)⁻¹) *
      (Complex.Gamma (2 - c) * Complex.Gamma (c - a - b) *
        (Complex.Gamma (1 - a))⁻¹ * (Complex.Gamma (1 - b))⁻¹) =
    (c - 1) / (c - a - b) := by
  obtain ⟨H, hH⟩ := gauss_hypergeometric_exists
  have hm : (1 / 2 : ℂ) ∈ gaussCutPlane := by norm_num [gaussCutPlane]
  have hn := gaussCutPlane_isOpen.mem_nhds hm
  have key {A B C D : ℂ} (h1 : ∀ z ∈ gaussCutPlane, gaussFMinus H a b c z = A * gaussGMinus H a b c z + B * gaussGPlus H a b c z)
      (h2 : ∀ z ∈ gaussCutPlane, gaussFPlus H a b c z = C * gaussGMinus H a b c z + D * gaussGPlus H a b c z) : A * D - B * C = (c - 1) / (c - a - b) := by
    obtain ⟨g1, g2, -⟩ := gauss_local_basis_one a hH b hδ
    have d {f : ℂ → ℂ} {A B : ℂ} (h : ∀ z ∈ gaussCutPlane, f z = A * gaussGMinus H a b c z + B * gaussGPlus H a b c z) :
        deriv f (1 / 2) = A * deriv (gaussGMinus H a b c) (1 / 2) + B * deriv (gaussGPlus H a b c) (1 / 2) :=
      (EventuallyEq.deriv_eq (eventually_of_mem hn h)).trans (((g1.differentiableAt hn).hasDerivAt.const_mul A).add ((g2.differentiableAt hn).hasDerivAt.const_mul B)).deriv
    have w1 := gaussFPlus_wronskian_identity hH a b c hc _ hm
    have w2 := gaussGPlus_wronskian_identity hH a b c hδ _ hm
    rw [h1 _ hm, h2 _ hm, d h1, d h2] at w1
    have h3 : (1 / 2 : ℂ) ^ (-c) * (1 - 1 / 2 : ℂ) ^ (c - a - b - 1) ≠ 0 :=
      mul_ne_zero (Complex.cpow_ne_zero_iff.2 (.inl (by norm_num))) (Complex.cpow_ne_zero_iff.2 (.inl (by norm_num)))
    rw [eq_div_iff (by simpa using hδ 0)]
    refine mul_right_cancel₀ h3 ?_
    linear_combination (A * D - B * C) * w2 - w1
  exact key (gauss_connection_minus hH hc hδ) (gauss_connection_plus hH hc hδ)

end DOZZ.Proofs
