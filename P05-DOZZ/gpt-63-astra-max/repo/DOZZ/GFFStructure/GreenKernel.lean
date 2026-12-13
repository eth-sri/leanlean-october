/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GFFStructure.CircleCovariance
public import DOZZ.GFFStructure.HolderVersions
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.Topology.Sequences

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Metric _root_.ProbabilityTheory _root_.Set
open scoped Distributions _root_.ENNReal _root_.NNReal Topology

/-!
# Continuous circle-average versions

The unit-mass pinning terms cancel from circle increments. Truncated logarithmic potentials control
their variances, and Gaussian scaling gives all even moment bounds. Width-one radius strips satisfy
the dimension-three Kolmogorov condition with exponents eight and four. The literal closed
covariance is jointly continuous, including all intersecting circle branches. Its continuity follows
from the given L² field rather than from separate branchwise derivatives. Clamped strip processes
admit Hölder modifications in a three-dimensional Hilbert carrier. A countable overlapping cover and
one measurable agreement event give a jointly measurable global version retaining the given witness.
-/

/-- The radius-truncated logarithmic potential has an explicit transport error bound. -/
theorem integral_circle_logmax_sub_le (x y : ℂ) (r s : ℝ) :
    (∫ z, Real.log (max (Real.exp (-s)) ‖y - z‖) ∂circleMeasure x r) -
      Real.log (Real.exp (-s)) ≤
        (‖x - y‖ + |Real.exp (-r) - Real.exp (-s)|) / Real.exp (-s) := by
  let _ := circleMeasure_isProbability x r
  let a := Real.exp (-r)
  let b := Real.exp (-s)
  let D := ‖x - y‖ + |a - b|
  have hb : 0 < b := Real.exp_pos _
  have hD : 0 ≤ D := add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hlog : Continuous (fun z => Real.log (max b ‖y - z‖)) :=
    (continuous_const.max (continuous_const.sub continuous_id).norm).log
      (fun _ => ne_of_gt (hb.trans_le (le_max_left _ _)))
  have hpoint : ∀ᵐ z ∂circleMeasure x r, Real.log (max b ‖y - z‖) ≤ Real.log (b + D) := by
    filter_upwards [ae_norm_sub_center_circleMeasure x r] with z hz
    apply Real.log_le_log (hb.trans_le (le_max_left _ _))
    apply max_le (le_add_of_nonneg_right hD)
    have hdist : ‖y - z‖ ≤ ‖x - y‖ + a := by
      calc
        ‖y - z‖ = ‖(y - x) + (x - z)‖ := by ring
        _ ≤ ‖y - x‖ + ‖x - z‖ := norm_add_le _ _
      rw [norm_sub_rev y x, norm_sub_rev x z, hz]
    have hab := le_abs_self (a - b)
    linarith
  have hmean := integral_mono_ae (integrable_circleMeasure_of_circleIntegrable x r hlog.measurable hlog.continuousOn.circleIntegrable') (integrable_const (Real.log (b + D))) hpoint
  rw [integral_const, probReal_univ, one_smul] at hmean
  have hratio : Real.log (b + D) - Real.log b ≤ D / b := by
    have h := Real.log_le_sub_one_of_pos (div_pos (add_pos_of_pos_of_nonneg hb hD) hb)
    rw [Real.log_div (ne_of_gt (add_pos_of_pos_of_nonneg hb hD)) (ne_of_gt hb)] at h
    have he : (b + D) / b - 1 = D / b := by field_simp; ring
    rwa [he] at h
  bound

/-- Quantitative second moment bound for moving both the center and logarithmic radius. -/
theorem circleAverage_increment_variance_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (x y : ℂ) (r s : ℝ) :
    variance (fun ω => Xc ω x r - Xc ω y s) P ≤ |r - s| +
      2 * (‖x - y‖ + |Real.exp (-r) - Real.exp (-s)|) / Real.exp (-s) := by
  /- Center/radius increments are independent of the equator pin: only raw log energy remains. -/
  have circleAverage_increment_variance (x y : ℂ) (r s : ℝ) :
      variance (fun ω => Xc ω x r - Xc ω y s) P = r + s +
        2 * (∫ z, Real.log (max (Real.exp (-s)) ‖y - z‖) ∂circleMeasure x r) := by
    let _ := hX.1
    have hm : AEMeasurable (fun ω => Xc ω x r - Xc ω y s) P :=
      ((hc.2.1 x r).sub (hc.2.1 y s)).aemeasurable
    rw [← covariance_self hm,
      covariance_fun_sub_fun_sub (hc.2.1 x r) (hc.2.1 y s) (hc.2.1 x r) (hc.2.1 y s),
      circleAverage_covariance_self X Xc hX hc,
      circleAverage_covariance_self X Xc hX hc, covariance_comm (fun ω => Xc ω y s),
      circleAverage_covariance_integral P X Xc hX hc,
      integral_integral_gffKernel_eq_logmax, circleSelfEnergy_eq, circleSelfEnergy_eq]
    ring
  rw [circleAverage_increment_variance]
  have h := integral_circle_logmax_sub_le x y r s
  rw [Real.log_exp] at h
  grind

/-- The original circle witness as an element of the given probability space's L². -/
def circleAverageL2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ}
    (hc : IsCircleAverage P X Xc) (p : ℂ × ℝ) : Lp ℝ 2 P :=
  (hc.2.1 p.1 p.2).toLp (fun ω => Xc ω p.1 p.2)

/-- The chosen L² representative agrees with the original coordinate almost surely. -/
theorem circleAverageL2_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ}
    (hc : IsCircleAverage P X Xc) (p : ℂ × ℝ) :
    circleAverageL2 hc p =ᵐ[P] fun ω => Xc ω p.1 p.2 :=
  MemLp.coeFn_toLp _

/-- Circle averages depend continuously on center and radius in L², before construction of
an almost surely continuous sample version. -/
theorem continuous_circleAverageL2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) :
    Continuous (circleAverageL2 hc) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hbound q : ‖circleAverageL2 hc q - circleAverageL2 hc p‖ ^ 2 ≤
      |q.2 - p.2| + 2 * (‖q.1 - p.1‖ + |Real.exp (-q.2) - Real.exp (-p.2)|) /
        Real.exp (-p.2) := by
    /- Centering turns the L² increment norm into the circle increment variance. -/
    have circleAverageL2_norm_sub_sq (p q : ℂ × ℝ) :
        ‖circleAverageL2 hc p - circleAverageL2 hc q‖ ^ 2 =
          variance (fun ω => Xc ω p.1 p.2 - Xc ω q.1 q.2) P := by
      let _ := hX.1
      let D := circleAverageL2 hc p - circleAverageL2 hc q
      have hae : D =ᵐ[P] fun ω => Xc ω p.1 p.2 - Xc ω q.1 q.2 := by
        filter_upwards [Lp.coeFn_sub (circleAverageL2 hc p) _,
          circleAverageL2_ae_eq hc p, circleAverageL2_ae_eq hc q] with ω hD hp hq
        rw [hD, Pi.sub_apply, hp, hq]
      have hm : AEMeasurable (fun ω => Xc ω p.1 p.2 - Xc ω q.1 q.2) P :=
        ((hc.2.1 p.1 p.2).sub (hc.2.1 q.1 q.2)).aemeasurable
      have hmean : (∫ ω, D ω ∂P) = 0 := by
        rw [integral_congr_ae hae]
        have hi := integral_sub ((hc.2.1 p.1 p.2).integrable (by norm_num))
          ((hc.2.1 q.1 q.2).integrable (by norm_num))
        rw [hi, (circleAverage_isGaussianProcess P X Xc hX hc).2,
          (circleAverage_isGaussianProcess P X Xc hX hc).2, sub_self]
      have hcov := covariance_L2_eq D D
      rw [hmean, zero_mul, sub_zero, real_inner_self_eq_norm_sq] at hcov
      rw [← covariance_self hm, ← covariance_congr_ae hae hae, hcov]
    rw [circleAverageL2_norm_sub_sq]
    exact circleAverage_increment_variance_le P X Xc hX hc _ _ _ _
  have hb : Tendsto (fun q =>
      |q.2 - p.2| + 2 * (‖q.1 - p.1‖ + |Real.exp (-q.2) - Real.exp (-p.2)|) /
        Real.exp (-p.2)) (𝓝 p) (𝓝 0) := by
    have h : Continuous (fun q : ℂ × ℝ =>
      |q.2 - p.2| + 2 * (‖q.1 - p.1‖ + |Real.exp (-q.2) - Real.exp (-p.2)|) /
        Real.exp (-p.2)) := by fun_prop
    simpa only [sub_self, norm_zero, abs_zero, zero_add, mul_zero, zero_div, add_zero]
      using h.continuousAt.tendsto (x := p)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp (squeeze_zero (fun q => sq_nonneg _)
    hbound hb)

/-- Coordinatewise modifications preserve the energy-limit clause of `DOZZ.IsCircleAverage` and L²
membership; the only separate requirement is its literal measurability clause. -/
theorem isCircleAverage_of_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc Y : Ω → ℂ → ℝ → ℝ)
    (hc : IsCircleAverage P X Xc)
    (hmeas : ∀ r, Measurable (fun p : Ω × ℂ => Y p.1 p.2 r))
    (heq : ∀ x r, (Y · x r) =ᵐ[P] (Xc · x r)) :
    IsCircleAverage P X Y := by
  refine ⟨hmeas, (fun x r => MemLp.ae_eq (heq x r).symm (hc.2.1 x r)), ?_⟩
  intro x r f hf
  have hn n : eLpNorm (fun ω => X ω (f n) - Y ω x r) 2 P =
      eLpNorm (fun ω => X ω (f n) - Xc ω x r) 2 P := by
    apply eLpNorm_congr_ae
    filter_upwards [heq x r] with ω hω
    rw [hω]
  simpa [hn] using hc.2.2 x r f hf

/-- A uniform local variance bound on each bounded logarithmic-radius strip. -/
theorem circleAverage_increment_variance_le_on_strip {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (x y : ℂ) (r s S : ℝ)
    (hs : s ≤ S) (hrs : |r - s| ≤ 1) :
    variance (fun ω => Xc ω x r - Xc ω y s) P ≤
      (5 + 2 * Real.exp S) * (‖x - y‖ + |r - s|) := by
  have h := circleAverage_increment_variance_le P X Xc hX hc x y r s
  /- Relative radius error is controlled locally by logarithmic radius error. -/
  have hradius : |Real.exp (-r) - Real.exp (-s)| / Real.exp (-s) ≤ 2 * |r - s| := by
    have he : (Real.exp (-r) - Real.exp (-s)) / Real.exp (-s) = Real.exp (s - r) - 1 := by
      rw [sub_div, div_self (Real.exp_ne_zero _), ← Real.exp_sub]
      ring
    have h := Real.abs_exp_sub_one_le (x := s - r) (by simpa [abs_sub_comm] using hrs)
    rw [← he, abs_div, abs_of_pos (Real.exp_pos _)] at h
    simpa [abs_sub_comm] using h
  have hcenter : ‖x - y‖ / Real.exp (-s) ≤ Real.exp S * ‖x - y‖ := by
    rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs) (norm_nonneg _)
  conv at h => rhs; rhs; equals 2 * (‖x - y‖ / Real.exp (-s)) +
    2 * (|Real.exp (-r) - Real.exp (-s)| / Real.exp (-s)) =>
    ring
  have hn := norm_nonneg (x - y)
  have ha := abs_nonneg (r - s)
  have he := Real.exp_pos S
  nlinarith

/-- Even moments of a centered real Gaussian scale as the corresponding variance power,
including the zero-variance law. -/
theorem integral_abs_pow_gaussianReal (v : ℝ≥0) (m : ℕ) :
    (∫ x : ℝ, |x| ^ (2 * m) ∂gaussianReal 0 v) =
      v ^ m * (∫ x : ℝ, |x| ^ (2 * m) ∂gaussianReal 0 1) := by
  let a := Real.sqrt v
  have ha2 : a ^ 2 = v := Real.sq_sqrt v.coe_nonneg
  rw [← show (gaussianReal 0 1).map (a * ·) = gaussianReal 0 v by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq ha2,
    integral_map (by fun_prop) (by fun_prop)]
  have hp x : |a * x| ^ (2 * m) = v ^ m * |x| ^ (2 * m) := by
    simp [abs_mul, mul_pow, pow_mul, ha2]
  simp_rw [hp]
  exact integral_const_mul _ _

/-- Gaussian even moments are controlled by any nonnegative variance bound. -/
theorem hasGaussianLaw_integral_abs_pow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (U : Ω → ℝ) (hG : HasGaussianLaw U P)
    (hmean : (∫ ω, U ω ∂P) = 0) (m : ℕ) {B : ℝ}
    (hB : variance U P ≤ B) :
    (∫ ω, |U ω| ^ (2 * m) ∂P) ≤
      B ^ m * (∫ x : ℝ, |x| ^ (2 * m) ∂gaussianReal 0 1) := by
  have he : (∫ ω, |U ω| ^ (2 * m) ∂P) =
      variance U P ^ m * (∫ x : ℝ, |x| ^ (2 * m) ∂gaussianReal 0 1) := by
    have hi := integral_map hG.aemeasurable
      (show AEStronglyMeasurable (fun x : ℝ => |x| ^ (2 * m)) (P.map U) by fun_prop)
    rw [hG.map_eq_gaussianReal, hmean, integral_abs_pow_gaussianReal,
      Real.coe_toNNReal _ (variance_nonneg _ _)] at hi
    exact hi.symm
  exact he ▸ mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (variance_nonneg _ _) hB _)
    (integral_nonneg (fun x => pow_nonneg (abs_nonneg x) _))

/-- Every width-one radius strip satisfies the dimension-three Kolmogorov condition with
moment exponent eight and distance exponent four. This is a moment estimate, not a sample
continuity theorem. -/
theorem circleAverage_isKolmogorovProcess_on_strip {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (S : ℝ) :
    ∃ M : ℝ≥0, IsKolmogorovProcess
      (fun p : {p : ℂ × ℝ // p.2 ∈ Icc S (S + 1)} => (Xc · p.val.1 p.val.2))
      P 8 4 M := by
  let _ := hX.1
  let C := 2 * (5 + 2 * Real.exp (S + 1))
  let A := ∫ x : ℝ, |x| ^ 8 ∂gaussianReal 0 1
  have hC : 0 ≤ C := by positivity
  have hA : 0 ≤ A := integral_nonneg (fun x => pow_nonneg (abs_nonneg x) _)
  let M : ℝ≥0 := ⟨C ^ 4 * A, mul_nonneg (pow_nonneg hC _) hA⟩
  refine ⟨M, IsKolmogorovProcess.mk_of_secondCountableTopology
    (fun p => circleAverage_measurable_eval X Xc hc _ _) ?_ (by norm_num) (by norm_num)⟩
  intro p q
  let U : Ω → ℝ := fun ω => Xc ω p.val.1 p.val.2 - Xc ω q.val.1 q.val.2
  have hG :=
    (circleAverage_isGaussianProcess P X Xc hX hc).1.hasGaussianLaw_fun_sub
      (s := p.val) (t := q.val)
  have hmean : (∫ ω, U ω ∂P) = 0 := by
    rw [integral_sub ((hc.2.1 p.val.1 p.val.2).integrable (by norm_num))
      ((hc.2.1 q.val.1 q.val.2).integrable (by norm_num)), (circleAverage_isGaussianProcess P X Xc hX hc).2,
      (circleAverage_isGaussianProcess P X Xc hX hc).2, sub_self]
  have hmoment : (∫ ω, |U ω| ^ 8 ∂P) ≤ (C ^ 4 * A) * dist p q ^ 4 := by
    /- On a radius strip of width one, the increment variance is uniformly bounded by the
ambient product distance. The center may range over the whole plane. -/
    have circleAverage_increment_variance_le_dist_on_strip :
        variance (fun ω => Xc ω p.val.1 p.val.2 - Xc ω q.val.1 q.val.2) P ≤
          (2 * (5 + 2 * Real.exp (S + 1))) * dist p q := by
      have hsum : ‖p.val.1 - q.val.1‖ + |p.val.2 - q.val.2| ≤ 2 * dist p q := by
        change _ ≤ 2 * max _ _
        rw [dist_eq_norm, Real.dist_eq]
        have h1 := le_max_left ‖p.val.1 - q.val.1‖ |p.val.2 - q.val.2|
        have h2 := le_max_right ‖p.val.1 - q.val.1‖ |p.val.2 - q.val.2|
        linarith
      exact (circleAverage_increment_variance_le_on_strip P X Xc hX hc
        p.val.1 q.val.1 p.val.2 q.val.2 (S + 1) q.property.2 (by
          apply abs_le.mpr
          constructor <;> linarith [p.property.1, p.property.2, q.property.1, q.property.2])).trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring))
    have hm := hasGaussianLaw_integral_abs_pow_le U hG hmean 4
      (circleAverage_increment_variance_le_dist_on_strip)
    exact hm.trans_eq (by ring)
  conv_lhs => equals ENNReal.ofReal (∫ ω, |U ω| ^ 8 ∂P) =>
    rw [ofReal_integral_eq_lintegral_ofReal (by
      simpa only [Real.norm_eq_abs] using
        (hG.memLp (by norm_num)).integrable_norm_pow')
      (Eventually.of_forall (fun ω => pow_nonneg (abs_nonneg (U ω)) 8))]
    apply lintegral_congr
    intro ω
    rw [edist_dist, Real.dist_eq]
    simpa only [ENNReal.rpow_ofNat, U] using (ENNReal.ofReal_pow (abs_nonneg _) 8).symm
  have hb := ENNReal.ofReal_le_ofReal hmoment
  rw [ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hC _) hA),
    ENNReal.ofReal_pow (dist_nonneg : 0 ≤ dist p q) 4] at hb
  change _ ≤ _ at hb
  rw [edist_dist, ENNReal.rpow_ofNat, ← ENNReal.ofReal_coe_nnreal (p := M)]
  exact hb

/-- Every L² circle representative has zero expectation. -/
theorem circleAverageL2_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (p : ℂ × ℝ) :
    (∫ ω, circleAverageL2 hc p ω ∂P) = 0 := by
  exact integral_congr_ae (circleAverageL2_ae_eq hc p) ▸ (circleAverage_isGaussianProcess P X Xc hX hc).2 p.1 p.2

/-- Once a jointly measurable continuous coordinatewise version has been constructed, it satisfies
every clause of the conclusion of `DOZZ.exists_continuous_circleAverage`. -/
theorem continuous_circleAverage_version_spec {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc Y : Ω → ℂ → ℝ → ℝ)
    (hc : IsCircleAverage P X Xc)
    (hmeas : Measurable (fun p : Ω × (ℂ × ℝ) => Y p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Y ω p.1 p.2))
    (heq : ∀ x r, (Y · x r) =ᵐ[P] (Xc · x r)) :
    IsCircleAverage P X Y ∧
      Measurable (fun p : Ω × (ℂ × ℝ) => Y p.1 p.2.1 p.2.2) ∧
      (∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Y ω p.1 p.2)) ∧
      (∀ x r, (Y · x r) =ᵐ[P] (Xc · x r)) := by
  refine ⟨isCircleAverage_of_ae_eq P X Xc Y hc ?_ heq, hmeas, hcont, heq⟩
  fun_prop

/-- Hilbert coordinates for the three-dimensional circle parameter space. -/
abbrev CircleParameter := WithLp 2 (ℂ × ℝ)

/-- Clamp the logarithmic radius to a width-one closed strip. -/
def circleStripParameter (S : ℝ) (p : CircleParameter) :
    {p : ℂ × ℝ // p.2 ∈ Icc S (S+1)} :=
  ⟨(p.fst, max S (min p.snd (S+1))), by
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩⟩

/-- Clamping does not increase the parameter distance. -/
theorem circleStripParameter_lipschitz (S : ℝ) :
    LipschitzWith 1 (circleStripParameter S) := by
  have hf : LipschitzWith 1 (fun p : CircleParameter => p.fst) :=
    LipschitzWith.of_edist_le (WithLp.edist_fst_le)
  have hclip : LipschitzWith 1 (fun p : CircleParameter => max S (min p.snd (S+1))) := by
    simpa [max_comm] using ((LipschitzWith.of_edist_le (WithLp.edist_snd_le)).min_const (S+1)).max_const S
  intro p q
  change edist (p.fst, max S (min p.snd (S+1)))
    (q.fst, max S (min q.snd (S+1))) ≤ 1 * edist p q
  simpa using (hf.prodMk hclip) p q

/-- Pulling a Kolmogorov process back through a contraction preserves its constants. -/
theorem IsKolmogorovProcess.comp_one {T U Ω E : Type*} [PseudoEMetricSpace T]
    [PseudoEMetricSpace U] [PseudoEMetricSpace E] [MeasurableSpace Ω]
    {X : T → Ω → E} {P : Measure Ω} {p q : ℝ} {M : ℝ≥0}
    (hX : IsKolmogorovProcess X P p q M) {f : U → T} (hf : LipschitzWith 1 f) :
    IsKolmogorovProcess (fun t => X (f t)) P p q M := by
  refine ⟨fun s t => hX.measurablePair _ _, ?_, hX.p_pos, hX.q_pos⟩
  intro s t
  apply (hX.kolmogorovCondition _ _).trans
  exact mul_le_mul le_rfl (ENNReal.rpow_le_rpow (by simpa using hf s t) hX.q_pos.le) zero_le zero_le

/-- The Hilbert parameter carrier has real dimension three. -/
theorem finrank_circleParameter : Module.finrank ℝ CircleParameter = 3 := by
  rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_prod]
  norm_num

/-- A countable overlapping open radius cover, with a quarter-unit interior margin. -/
def circleVersionStrip (k : ℤ) : Set (ℂ × ℝ) :=
  {p | (k : ℝ)/2-1/4 < p.2 ∧ p.2 < (k : ℝ)/2+3/4}

/-- Each strip is open in both circle parameters. -/
theorem isOpen_circleVersionStrip (k : ℤ) : IsOpen (circleVersionStrip k) := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd continuous_const)

/-- Every circle parameter lies in one of the overlapping strips. -/
theorem exists_mem_circleVersionStrip (p : ℂ × ℝ) : ∃ k, p ∈ circleVersionStrip k := by
  refine ⟨⌊2*p.2⌋, ?_⟩
  have hlow := Int.floor_le (2*p.2)
  have hupp := Int.lt_floor_add_one (2*p.2)
  constructor <;> linarith

/-- Jointly continuous modification of the given witness (see [KRV, §2.1]). Continuity is not
asserted for an arbitrary original witness. -/
theorem exists_continuous_circleAverage {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) :
    ∃ Y : Ω → ℂ → ℝ → ℝ,
      IsCircleAverage P X Y ∧
      Measurable (fun p : Ω × (ℂ × ℝ) => Y p.1 p.2.1 p.2.2) ∧
      (∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Y ω p.1 p.2)) ∧
      (∀ x r, (Y · x r) =ᵐ[P] (Xc · x r)) := by
  /- A clamped circle process has a measurable version with every sample path continuous. -/
  have exists_continuous_clamped_circleAverage (S : ℝ) :
      ∃ Z : (ℂ × ℝ) → Ω → ℝ,
        (∀ p, Measurable (Z p)) ∧ (∀ ω, Continuous (Z · ω)) ∧
        ∀ p, Z p =ᵐ[P] (Xc · p.1 (max S (min p.2 (S+1)))) := by
    let _ := hX.1
    obtain ⟨M, hM⟩ := circleAverage_isKolmogorovProcess_on_strip P X Xc hX hc S
    have hcover := isCoverWithBoundedCoveringNumber_balls CircleParameter
    rw [finrank_circleParameter] at hcover
    obtain ⟨Y, hYmeas, hYeq, hYholder⟩ := exists_modification_holder' hcover
      (DOZZ.Proofs.IsKolmogorovProcess.comp_one hM (circleStripParameter_lipschitz S)).IsAEKolmogorovProcess (fun n => by finiteness) (by norm_num) (by norm_num)
    have hYcont ω : Continuous (Y · ω) := by
      apply continuous_iff_continuousAt.mpr
      intro p
      obtain ⟨U, hU, hholder⟩ := hYholder ω p
      obtain ⟨C, hC⟩ := hholder (1/16) (by norm_num) (by norm_num)
      exact (hC.continuousOn (by norm_num)).continuousAt hU
    refine ⟨fun p => Y (WithLp.toLp 2 p), fun p => hYmeas _,
      fun ω => (hYcont ω).comp (WithLp.prod_continuous_toLp 2 ℂ ℝ), ?_⟩
    intro p
    exact hYeq _
  have hlocal (k : ℤ) := exists_continuous_clamped_circleAverage ((k : ℝ)/2-1/4)
  choose Z hZmeas hZcont hZeq using hlocal
  have hZeq' k p (hp : p ∈ circleVersionStrip k) :
      Z k p =ᵐ[P] (Xc · p.1 p.2) := by
    simpa only [show max ((k : ℝ)/2-1/4) (min p.2 ((k/2-1/4)+1)) = p.2 by
        rw [min_eq_left (by change p.2 ≤ _; dsimp [circleVersionStrip] at hp; linarith),
          max_eq_right hp.1.le]] using hZeq k p
  obtain ⟨Y, hYmeas, hYcont, hYeq, hYjoint⟩ :=
    exists_continuous_modification_of_open_cover P (fun p ω => Xc ω p.1 p.2)
      circleVersionStrip isOpen_circleVersionStrip exists_mem_circleVersionStrip
      Z hZmeas hZcont hZeq'
  exact ⟨fun ω x r => Y (x,r) ω,
    continuous_circleAverage_version_spec P X Xc (fun ω x r => Y (x,r) ω)
      hc hYjoint (ae_of_all P hYcont) (fun x r => hYeq (x,r))⟩

/-!
# Literal smooth exterior Poisson collars

Normalized positive radial bumps give the exact collar densities required by
`DOZZ.exists_exteriorPinned_markov_uniform`. Their Cartesian formula is smooth across the apparent
center pole, because the radial support has a positive gap. The actual TestFn values, compact
support, separated-disk exterior support, pin-circle containment, shrinking support and polar
formula are proved. Boundary weights have deterministic bounds on every compact inner disk.
-/

/-- A normalized smooth radial density strictly inside the positive collar interval. -/
def poissonCollarDensity (ε : ℝ) (hε : 0 < ε) (k : ℕ) : ℝ → ℝ :=
  (⟨ε/(8*((k : ℝ)+1)), ε/(4*((k : ℝ)+1)), by positivity, by
    have hp : 0 < ε/(8*((k : ℝ)+1)) := by positivity
    calc
      _ < 2*(ε/(8*((k : ℝ)+1))) := by linarith
      _ = ε/(4*((k : ℝ)+1)) := by
        field_simp [show (k : ℝ)+1 ≠ 0 by positivity]
        ring⟩ :
    ContDiffBump (ε/(2*((k : ℝ)+1)))).normed volume

/-- The radial collar density is smooth. -/
theorem poissonCollarDensity_contDiff (ε : ℝ) (hε : 0 < ε) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (poissonCollarDensity ε hε k) := ContDiffBump.contDiff_normed _

/-- The normalized density is nonnegative. -/
theorem poissonCollarDensity_nonneg (ε : ℝ) (hε : 0 < ε) (k : ℕ) (t : ℝ) :
    0 ≤ poissonCollarDensity ε hε k t := ContDiffBump.nonneg_normed _ _

/-- Normalization gives total radial mass one. -/
theorem integral_poissonCollarDensity (ε : ℝ) (hε : 0 < ε) (k : ℕ) :
    (∫ t : ℝ, poissonCollarDensity ε hε k t) = 1 := ContDiffBump.integral_normed _

/-- The normalized collar density has compact support. -/
theorem poissonCollarDensity_hasCompactSupport (ε : ℝ) (hε : 0 < ε) (k : ℕ) :
    HasCompactSupport (poissonCollarDensity ε hε k) := ContDiffBump.hasCompactSupport_normed _

/-- The collar support stays strictly between zero and its prescribed width. -/
theorem tsupport_poissonCollarDensity_subset (ε : ℝ) (hε : 0 < ε) (k : ℕ) :
    tsupport (poissonCollarDensity ε hε k) ⊆ Ioo 0 (ε/(k+1)) := by
  rw [poissonCollarDensity, ContDiffBump.tsupport_normed_eq]
  intro t ht
  have hk : 0 < (k : ℝ)+1 := by positivity
  have hdist : |t - ε/(2*(k+1))| ≤ ε/(4*(k+1)) := ht
  have htlo := (abs_le.mp hdist).1
  have hthi := (abs_le.mp hdist).2
  have he := div_pos hε hk
  have h2 : ε/(2*(k+1)) = (ε/(k+1))/2 := by field_simp
  have h4 : ε/(4*(k+1)) = (ε/(k+1))/4 := by field_simp
  grind

/-- Radial normalization maps every nonzero displacement to the boundary circle. -/
theorem norm_poissonBoundaryDirection (c w : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hw : w ≠ c) :
    ‖ρ*(w-c)/‖w-c‖‖ = ρ := by
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw))]

/-- The Cartesian collar is separated from the center and lies in its outer annulus. -/
theorem tsupport_poissonCollarValue_annulus (c z : ℂ) (ρ ε : ℝ) (hρ : 0 < ρ)
    (hz : z ∈ ball c ρ) (q : ℝ → ℝ) (hq : tsupport q ⊆ Ioo 0 ε) :
    tsupport (poissonCollarValue c z ρ hρ hz q) ⊆
      {w | ρ < ‖w-c‖ ∧ ‖w-c‖ < ρ+ε} := by
  /- The support of a Poisson collar lies over the support of its radial density. -/
  have tsupport_poissonCollarValue_subset :
      tsupport (poissonCollarValue c z ρ hρ hz q) ⊆
        (‖·-c‖-ρ) ⁻¹' tsupport q := by
    apply closure_minimal
    · intro w hw
      apply subset_closure
      contrapose! hw
      simp only [Function.mem_support, not_ne_iff] at hw ⊢
      simp [poissonCollarValue, hw, zero_mul, zero_div]
    · exact (isClosed_tsupport q).preimage (by fun_prop)
  intro w hw
  have h := hq (tsupport_poissonCollarValue_subset hw)
  grind

/-- The Cartesian Poisson collar has compact support whenever the radial support is bounded. -/
theorem poissonCollarValue_hasCompactSupport (c z : ℂ) (ρ ε : ℝ) (hρ : 0 < ρ)
    (hz : z ∈ ball c ρ) (q : ℝ → ℝ) (hq : tsupport q ⊆ Ioo 0 ε) :
    HasCompactSupport (poissonCollarValue c z ρ hρ hz q) := by
  apply (isCompact_closedBall c (ρ+ε)).of_isClosed_subset (isClosed_tsupport _)
  intro w hw
  exact mem_closedBall.mpr (by simpa [dist_eq_norm] using (tsupport_poissonCollarValue_annulus c z ρ ε hρ hz q hq hw).2.le)

/-- The collar vanishes on the whole inner disk, including its apparent Cartesian pole. -/
theorem poissonCollarValue_eq_zero_inside (c z : ℂ) (ρ ε : ℝ) (hρ : 0 < ρ)
    (hz : z ∈ ball c ρ) (q : ℝ → ℝ) (hq : tsupport q ⊆ Ioo 0 ε)
    {w : ℂ} (hw : w ∈ ball c ρ) : poissonCollarValue c z ρ hρ hz q w = 0 := by
  have hn : ‖w-c‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hw
  have hqzero : q (‖w-c‖-ρ) = 0 := image_eq_zero_of_notMem_tsupport (fun h => by
    have hp := (hq h).1
    linarith)
  simp [poissonCollarValue, hqzero, zero_mul, zero_div]

/-- The apparent center singularity is removed by the positive radial support gap. -/
theorem contDiff_poissonCollarValue (c z : ℂ) (ρ ε : ℝ) (hρ : 0 < ρ)
    (hz : z ∈ ball c ρ) (q : ℝ → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hqs : tsupport q ⊆ Ioo 0 ε) :
    ContDiff ℝ (⊤ : ℕ∞) (poissonCollarValue c z ρ hρ hz q) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w = c
  · subst w
    exact contDiffAt_const.congr_of_eventuallyEq (eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ))
      (fun v => poissonCollarValue_eq_zero_inside c z ρ ε hρ hz q hqs))
  · have hsub : ContDiffAt ℝ (⊤ : ℕ∞) (·-c) w :=
      contDiffAt_id.sub contDiffAt_const
    have hn := hsub.norm ℝ (sub_ne_zero.mpr hw)
    have hscalar : ContDiffAt ℝ (⊤ : ℕ∞) (ρ/‖·-c‖) w :=
      contDiffAt_const.div hn (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw))
    have hbound : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun v => c+ρ*(v-c)/‖v-c‖-z) w := by
      have h : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun v => c + (ρ/‖v-c‖) • (v-c) - z) w :=
        (contDiffAt_const.add (hscalar.smul hsub)).sub contDiffAt_const
      convert h using 1
      funext v
      simp only [Complex.real_smul, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
      ring
    exact ((hq.contDiffAt.comp w (hn.sub contDiffAt_const)).mul contDiffAt_const).div ((contDiffAt_const.mul hn).mul (hbound.norm_sq ℝ)) (by
      apply mul_ne_zero
      · exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
          (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw))
      · have poissonBoundary_ne : c+ρ*(w-c)/‖w-c‖-z ≠ 0 := by
          intro h
          have hn := norm_poissonBoundaryDirection c w ρ hρ hw
          conv at hn => lhs; rhs; equals z-c => linear_combination h
          have hz' := hz
          simp [mem_ball, dist_eq_norm] at hz'
          exact hz'.ne hn
        exact pow_ne_zero _ (norm_ne_zero_iff.mpr (poissonBoundary_ne)))

/-- The literal Cartesian density `DOZZ.poissonCollarValue` is an actual compactly supported smooth
test. -/
def poissonCollarTest (c z : ℂ) (ρ ε : ℝ) (hρ : 0 < ρ)
    (hz : z ∈ ball c ρ) (q : ℝ → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hqs : tsupport q ⊆ Ioo 0 ε) : TestFn :=
  ⟨poissonCollarValue c z ρ hρ hz q,
    contDiff_poissonCollarValue c z ρ ε hρ hz q hq hqs,
    poissonCollarValue_hasCompactSupport c z ρ ε hρ hz q hqs, subset_univ _⟩

/-- The test has exactly the pointwise value `DOZZ.poissonCollarValue`. -/
theorem poissonCollarTest_apply (c z : ℂ) (ρ ε : ℝ) (hρ : 0 < ρ)
    (hz : z ∈ ball c ρ) (q : ℝ → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hqs : tsupport q ⊆ Ioo 0 ε) (w : ℂ) :
    poissonCollarTest c z ρ ε hρ hz q hq hqs w = poissonCollarValue c z ρ hρ hz q w := rfl

/-- A collar of one disk stays outside every separated disk. -/
theorem tsupport_poissonCollarTest_exterior {n : ℕ} (c : Fin n → ℂ) (ρ ε δ : ℝ)
    (hρ : 0 < ρ) (hεδ : ε < δ/2)
    (hsep : ∀ i j, i ≠ j → 2*ρ+δ ≤ dist (c i) (c j))
    (i : Fin n) (z : ℂ) (hz : z ∈ ball (c i) ρ) (q : ℝ → ℝ)
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqs : tsupport q ⊆ Ioo 0 ε) :
    tsupport (poissonCollarTest (c i) z ρ ε hρ hz q hq hqs) ⊆ (⋃ j, ball (c j) ρ)ᶜ := by
  intro w hw
  have hann := tsupport_poissonCollarValue_annulus (c i) z ρ ε hρ hz q hqs hw
  simp only [mem_compl_iff, mem_iUnion]
  rintro ⟨j, hj⟩
  have hjdist : dist w (c j) < ρ := hj
  have hidist : dist w (c i) < ρ+ε := by simpa [dist_eq_norm] using hann.2
  by_cases hij : i = j
  · subst j
    have hwρ : ρ < dist w (c i) := by simpa [dist_eq_norm] using hann.1
    grind
  · have hs := hsep i j hij
    have ht := dist_triangle (c i) w (c j)
    rw [dist_comm (c i) w] at ht
    have hlo : ρ < dist w (c i) := by simpa [dist_eq_norm] using hann.1
    linarith

/-- The width of every radial approximation is at most the original collar width. -/
theorem poissonCollarWidth_le (ε : ℝ) (hε : 0 < ε) (k : ℕ) :
    ε/(k+1) ≤ ε := by
  bound

/-- All collars stay strictly inside the prescribed exterior pin circle. -/
theorem tsupport_poissonCollarTest_inside_pin (c z : ℂ) (ρ ε δ R : ℝ)
    (hρ : 0 < ρ) (hεδ : ε < δ) (hc : ‖c‖+ρ+δ ≤ R)
    (hz : z ∈ ball c ρ) (q : ℝ → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hqs : tsupport q ⊆ Ioo 0 ε) :
    tsupport (poissonCollarTest c z ρ ε hρ hz q hq hqs) ⊆ ball 0 R := by
  intro w hw
  have hann := tsupport_poissonCollarValue_annulus c z ρ ε hρ hz q hqs hw
  have hn : ‖w‖ ≤ ‖w-c‖+‖c‖ := by
    simpa using norm_add_le (w-c) c
  have hwr : ‖w‖ < R := by linarith [hann.2]
  simpa using hwr

/-- The Poisson numerator is positive at every point of the open disk. -/
theorem poissonNumerator_pos (c z : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hz : z ∈ ball c ρ) :
    0 < ρ^2-‖z-c‖^2 := by
  have hzn := hz
  simp [mem_ball, dist_eq_norm] at hzn
  have hn := norm_nonneg (z-c)
  nlinarith

/-- A radially parametrized boundary displacement has the expected norm. -/
theorem norm_poissonPolarPoint_sub (c : ℂ) (u θ : ℝ) (hu : 0 ≤ u) :
    ‖c+u*Complex.exp (θ*Complex.I)-c‖ = u := by
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hu, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The radial collar widths tend to zero. -/
theorem tendsto_poissonCollarWidth (ε : ℝ) :
    Tendsto (fun k : ℕ => ε/(k+1)) atTop (𝓝 0) := by
  simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using (tendsto_const_div_atTop_nhds_zero_nat ε).comp
    (tendsto_add_atTop_nat 1)

/-- The boundary Poisson weight has a deterministic compact-set bound. -/
theorem poissonBoundaryWeight_le (c z w : ℂ) (ρ a : ℝ) (hρ : 0 < ρ)
    (haρ : a < ρ) (hz : ‖z-c‖ ≤ a) (hw : w ≠ c) :
    (ρ^2-‖z-c‖^2) / ‖c+ρ*(w-c)/‖w-c‖-z‖^2 ≤
      ρ^2/(ρ-a)^2 := by
  /- The squared Poisson denominator is uniformly positive on compact inner disks. -/
  have hden : 0 < (ρ-a)^2 ∧ (ρ-a)^2 ≤ ‖c+ρ*(w-c)/‖w-c‖-z‖^2 := by
    have poissonBoundary_norm_lower : ρ-a ≤ ‖c+ρ*(w-c)/‖w-c‖-z‖ := by
      let b := ρ*(w-c)/(‖w-c‖ : ℂ)
      have hb := norm_poissonBoundaryDirection c w ρ hρ hw
      have htri : ‖b‖ ≤ ‖c+b-z‖+‖z-c‖ := by
        have h := norm_add_le (c+b-z) (z-c)
        have he : c+b-z+(z-c) = b := by ring
        rwa [he] at h
      linarith
    have hgap := sub_pos.mpr haρ
    exact ⟨sq_pos_of_pos hgap, pow_le_pow_left₀ hgap.le (poissonBoundary_norm_lower) 2⟩
  bound

/-- The boundary Poisson weight has normalized circle average one. -/
theorem circleAverage_poissonKernel_eq_one (c z : ℂ) (ρ : ℝ)
    (hz : z ∈ ball c ρ) : Real.circleAverage (poissonKernel c z) c ρ = 1 := by
  simpa [Pi.smul_def, smul_eq_mul, Pi.mul_def, mul_one] using (InnerProductSpace.harmonicOnNhd_const 1
   ).circleAverage_poissonKernel_smul hz

/-!
# Disk Green geometry and the exact restriction-energy bound

The literal zero extension `DOZZ.diskGreenKernel` is nonnegative and symmetric. Its regular
logarithmic numerator is smooth and harmonic on a neighborhood of the closed disk; its raw Green
ratio has zero logarithm on the boundary. The local diagonal-log estimate
`DOZZ.integrable_log_norm_sub_sq_on_pair_ball` proves square integrability on the disk product.
Actual test pairings are integrable, Fubini identifies the iterated covariance
`DOZZ.diskGreenCovariance`, and a Hilbert–Schmidt bound controls it by the disk L² restrictions.
-/

/-- The disk Green numerator-distance identity. -/
theorem diskGreen_norm_identity (ρ : ℝ) (u v : ℂ) :
    ‖ρ^2-u*star v‖^2 - ρ^2*‖u-v‖^2 =
      (ρ^2-‖u‖^2)*(ρ^2-‖v‖^2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- The regular Green numerator cannot vanish for two interior points. -/
theorem diskGreen_numerator_ne (c z w : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hz : z ∈ ball c ρ) (hw : w ∈ ball c ρ) :
    (ρ : ℂ)^2-(z-c)*star (w-c) ≠ 0 := by
  have hi := diskGreen_norm_identity ρ (z-c) (w-c)
  intro hzero
  rw [hzero, norm_zero, zero_pow (by norm_num)] at hi
  have hp := mul_pos (poissonNumerator_pos c z ρ hρ hz) (poissonNumerator_pos c w ρ hρ hw)
  have hs : 0 ≤ ρ^2*‖(z-c)-(w-c)‖^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

/-- The disk Green ratio exceeds one off the diagonal inside the disk. -/
theorem one_lt_diskGreen_ratio (c z w : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hz : z ∈ ball c ρ) (hw : w ∈ ball c ρ) (hzw : z ≠ w) :
    1 < ‖(ρ^2-(z-c)*star (w-c))/((ρ : ℂ)*(z-w))‖ := by
  have hi := diskGreen_norm_identity ρ (z-c) (w-c)
  have hgap := mul_pos (poissonNumerator_pos c z ρ hρ hz) (poissonNumerator_pos c w ρ hρ hw)
  conv at hi => lhs; rhs; rhs; lhs; rhs; ring
  have hn : 0 < ‖z-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
  have hnum : ρ*‖z-w‖ < ‖ρ^2-(z-c)*star (w-c)‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  bound

/-- The literal zero-extended disk Green kernel is nonnegative everywhere. -/
theorem diskGreenKernel_nonneg (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (z w : ℂ) :
    0 ≤ diskGreenKernel c ρ hρ z w := by
  unfold diskGreenKernel
  split_ifs with h
  · exact (Real.log_pos (one_lt_diskGreen_ratio c z w ρ hρ h.1 h.2.1 h.2.2)).le
  · exact le_rfl

/-- The logarithmic Green kernel is bounded by an explicit diagonal logarithm. -/
theorem diskGreenKernel_le_log_sub (c z w : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hz : z ∈ ball c ρ) (hw : w ∈ ball c ρ) (hzw : z ≠ w) :
    diskGreenKernel c ρ hρ z w ≤ Real.log (2*ρ)-Real.log ‖z-w‖ := by
  /- The disk Green ratio is controlled by the planar diagonal singularity. -/
  have diskGreen_ratio_le : ‖(ρ^2-(z-c)*star (w-c))/(ρ*(z-w))‖ ≤ 2*ρ/‖z-w‖ := by
    have diskGreen_numerator_norm_le : ‖ρ^2-(z-c)*star (w-c)‖ ≤ 2*ρ^2 := by
      refine le_trans (norm_sub_le _ _) ?_
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, norm_mul, norm_star]
      linarith only [mul_le_mul (mem_ball_iff_norm.mp hz).le (mem_ball_iff_norm.mp hw).le (norm_nonneg _) hρ.le]
    have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    refine le_of_le_of_eq (div_le_div_of_nonneg_right (diskGreen_numerator_norm_le) (by positivity)) ?_
    field_simp
  have hlog := Real.log_le_log (zero_lt_one.trans (one_lt_diskGreen_ratio c z w ρ hρ hz hw hzw))
    (diskGreen_ratio_le)
  rw [Real.log_div (by positivity : 2*ρ ≠ 0)
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzw))] at hlog
  rw [diskGreenKernel, ite_eq_left ⟨hz, hw, hzw⟩]
  exact hlog

/-- The squared kernel admits a square-integrable diagonal logarithm majorant. -/
theorem diskGreenKernel_sq_le (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (z w : ℂ) :
    diskGreenKernel c ρ hρ z w^2 ≤ 2*Real.log (2*ρ)^2 + 2*Real.log ‖z-w‖^2 := by
  /- The literal kernel has a global absolute-value majorant, also off the disk and diagonal. -/
  have h : |diskGreenKernel c ρ hρ z w| ≤ |Real.log (2*ρ)|+|Real.log ‖z-w‖| := by
    rw [abs_of_nonneg (diskGreenKernel_nonneg c ρ hρ z w)]
    by_cases h : z ∈ ball c ρ ∧ w ∈ ball c ρ ∧ z ≠ w
    · apply (diskGreenKernel_le_log_sub c z w ρ hρ h.1 h.2.1 h.2.2).trans
      grind
    · simp only [diskGreenKernel, h, ↓reduceIte]
      positivity
  have hn := diskGreenKernel_nonneg c ρ hρ z w
  rw [abs_of_nonneg hn] at h
  linarith only [(pow_le_pow_left₀ hn h 2), sq_nonneg (|Real.log (2*ρ)|-|Real.log ‖z-w‖|), sq_abs (Real.log (2*ρ)),
    sq_abs (Real.log ‖z-w‖)]

/-- Joint measurability includes the zero extension and the chosen diagonal values. -/
theorem measurable_diskGreenKernel (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) :
    Measurable (fun p : ℂ × ℂ => diskGreenKernel c ρ hρ p.1 p.2) := by
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  measurability

/-- The Green kernel is square integrable on every bounded planar product. -/
theorem integrable_diskGreenKernel_sq_on_pair_ball (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (R : ℝ) :
    IntegrableOn (fun p => (diskGreenKernel c ρ hρ p.1 p.2)^2)
      (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) R) (volume.prod volume) := by
  let _ := (isFiniteMeasure_restrict.mpr (by
    rw [Measure.prod_prod]
    have hb : volume (ball (0 : ℂ) R) ≠ ∞ := measure_ball_lt_top.ne
    exact ENNReal.mul_ne_top hb hb) : IsFiniteMeasure (((volume : Measure ℂ).prod (volume : Measure ℂ)).restrict (ball (0 : ℂ) R ×ˢ ball (0 : ℂ) R)))
  apply ((integrable_const _).add ((DOZZ.integrable_log_norm_sub_sq_on_pair_ball R).const_mul 2)).mono' ((measurable_diskGreenKernel c ρ hρ).pow_const 2).aestronglyMeasurable
  exact ae_of_all _ (fun p => by
    simpa using diskGreenKernel_sq_le c ρ hρ _ _)

/-- The disk is contained in an explicit origin-centered ball. -/
theorem disk_subset_origin_ball (c : ℂ) (ρ : ℝ) :
    ball c ρ ⊆ ball 0 (‖c‖+ρ+1) := by
  intro z hz
  have hz' := mem_ball_iff_norm.mp hz
  have hn : ‖z‖ ≤ ‖z-c‖+‖c‖ := by simpa using norm_add_le (z-c) c
  apply mem_ball.mpr
  rw [dist_zero_right]
  linarith

/-- The exact Green kernel belongs to the disk product L² space. -/
theorem memLp_diskGreenKernel_two (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) :
    MemLp (fun p => diskGreenKernel c ρ hρ p.1 p.2) 2
      ((volume.restrict (ball c ρ)).prod (volume.restrict (ball c ρ))) := by
  apply DOZZ.memLp_two_of_integrable_norm_sq (measurable_diskGreenKernel c ρ hρ).aestronglyMeasurable
  simpa using (by
      rw [Measure.prod_restrict]
      exact (integrable_diskGreenKernel_sq_on_pair_ball c ρ hρ _).mono_set
        (Set.prod_mono (disk_subset_origin_ball c ρ) (disk_subset_origin_ball c ρ)))

/-- Tensor products of global tests belong to L² on the actual disk product. -/
theorem memLp_testFnTensor_two_on_disk (c : ℂ) (ρ : ℝ) (f g : TestFn) :
    MemLp (fun p : ℂ × ℂ => f p.1*g p.2) 2
      ((volume.restrict (ball c ρ)).prod (volume.restrict (ball c ρ))) := by
  have h := DOZZ.memLp_testFnTensor_two_on_ball (‖c‖+ρ+1) f g
  rw [Measure.prod_restrict] at h ⊢
  exact h.mono_measure (Measure.restrict_mono
    (Set.prod_mono (disk_subset_origin_ball c ρ) (disk_subset_origin_ball c ρ)) le_rfl)

/-- Weighted Green pairings of global tests are integrable on the disk product. -/
theorem integrable_diskGreenTestPair (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (f g : TestFn) :
    Integrable (fun p => f p.1*diskGreenKernel c ρ hρ p.1 p.2*g p.2)
      ((volume.restrict (ball c ρ)).prod (volume.restrict (ball c ρ))) := by
  convert (memLp_diskGreenKernel_two c ρ hρ).integrable_mul
    (memLp_testFnTensor_two_on_disk c ρ f g) using 1
  funext p
  simp only [Pi.mul_apply]
  ring

/-- Fubini identifies the literal iterated Green covariance `DOZZ.diskGreenCovariance` with its
product pairing. -/
theorem diskGreenCovariance_eq_product (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (f g : TestFn) :
    diskGreenCovariance c ρ hρ f g =
      ∫ p : ℂ × ℂ, f p.1*diskGreenKernel c ρ hρ p.1 p.2*g p.2
        ∂(volume.restrict (ball c ρ)).prod (volume.restrict (ball c ρ)) := by
  rw [diskGreenCovariance, integral_prod _ (integrable_diskGreenTestPair c ρ hρ f g)]
  apply integral_congr_ae
  exact ae_of_all _ (fun z => by
    simp [← integral_const_mul]
    ring)

/-- The test tensor's squared integral factors into the two disk L² norms. -/
theorem integral_sq_testFnTensor_on_disk (c : ℂ) (ρ : ℝ) (f g : TestFn) :
    (∫ p : ℂ × ℂ, ‖f p.1*g p.2‖^2
      ∂(volume.restrict (ball c ρ)).prod (volume.restrict (ball c ρ))) =
        (∫ z in ball c ρ, ‖f z‖^2)*(∫ w in ball c ρ, ‖g w‖^2) := by
  simp_rw [norm_mul, mul_pow]
  exact integral_prod_mul (‖f ·‖^2) (‖g ·‖^2)

/-- The Hilbert–Schmidt bound is in the literal disk-restriction norms needed by Markov. -/
theorem abs_diskGreenCovariance_le_diskL2 (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (f g : TestFn) :
    |diskGreenCovariance c ρ hρ f g| ≤
      (∫ p : ℂ × ℂ, ‖diskGreenKernel c ρ hρ p.1 p.2‖^2
        ∂(volume.restrict (ball c ρ)).prod (volume.restrict (ball c ρ))) ^ (1/2 : ℝ) *
          ((∫ z in ball c ρ, ‖f z‖^2)*(∫ w in ball c ρ, ‖g w‖^2)) ^ (1/2 : ℝ) := by
  rw [diskGreenCovariance_eq_product]
  conv_lhs => rhs; rhs; equals (fun p => diskGreenKernel c ρ hρ p.1 p.2*(f p.1*g p.2)) =>
    funext p
    ring
  simpa only [integral_sq_testFnTensor_on_disk] using DOZZ.abs_integral_mul_le_l2
    _
    (memLp_diskGreenKernel_two c ρ hρ) (memLp_testFnTensor_two_on_disk c ρ f g)

/-- The regular numerator stays nonzero on the closed disk when the pole is interior. -/
theorem diskGreen_numerator_ne_on_closedBall (c z w : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hz : z ∈ closedBall c ρ) (hw : w ∈ ball c ρ) :
    ρ^2-(z-c)*star (w-c) ≠ 0 := by
  intro hzero
  have hn := congrArg norm (sub_eq_zero.mp hzero)
  simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ,
    norm_mul, norm_star] at hn
  linarith only [hn, (mul_le_mul_of_nonneg_right (mem_closedBall_iff_norm.mp hz) (norm_nonneg (w-c))), mul_lt_mul_of_pos_left (mem_ball_iff_norm.mp hw) hρ]

/-- The regular logarithmic numerator is harmonic on a neighborhood of the closed disk. -/
theorem harmonicOnNhd_diskGreen_regular (c w : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hw : w ∈ ball c ρ) :
    InnerProductSpace.HarmonicOnNhd
      (fun z => Real.log ‖ρ^2-(z-c)*star (w-c)‖) (closedBall c ρ) := by
  intro z hz
  exact AnalyticAt.harmonicAt_log_norm (by fun_prop)
    (diskGreen_numerator_ne_on_closedBall c z w ρ hρ hz hw)

/-- Inside the disk, off its diagonal, the literal Green kernel splits into three logs. -/
theorem diskGreenKernel_eq_log_parts (c z w : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hz : z ∈ ball c ρ) (hw : w ∈ ball c ρ) (hzw : z ≠ w) :
    diskGreenKernel c ρ hρ z w =
      Real.log ‖ρ^2-(z-c)*star (w-c)‖-Real.log ρ-Real.log ‖z-w‖ := by
  rw [diskGreenKernel, ite_eq_left ⟨hz, hw, hzw⟩, norm_div, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hρ, Real.log_div (norm_ne_zero_iff.mpr (diskGreen_numerator_ne c z w ρ hρ hz hw))
      (mul_ne_zero hρ.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzw))),
    Real.log_mul hρ.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzw))]
  ring

/-- The raw Green ratio equals one on the boundary, with an interior pole. -/
theorem diskGreen_ratio_eq_one_on_sphere (c z w : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hz : z ∈ sphere c ρ) (hw : w ∈ ball c ρ) :
    ‖(ρ^2-(z-c)*star (w-c))/((ρ : ℂ)*(z-w))‖ = 1 := by
  have hz' := mem_sphere_iff_norm.mp hz
  have hzw : z ≠ w := by intro h; subst w; exact (mem_ball_iff_norm.mp hw).ne hz'
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
  have hi := diskGreen_norm_identity ρ (z-c) (w-c)
  rw [hz', sub_self, zero_mul] at hi
  conv at hi => lhs; rhs; rhs; lhs; rhs; ring
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  conv_lhs => lhs; equals ρ*‖z-w‖ =>
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_pos hρ hn).le).mp
    rw [sub_eq_zero.mp hi]
    ring
  rw [div_self (mul_ne_zero hρ.ne' hn.ne')]

/-- A scalar Green covariance obeys the disk L² bound without a tensor square root. -/
theorem abs_diskGreenCovariance_self_le_diskL2 (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (f : TestFn) :
    |diskGreenCovariance c ρ hρ f f| ≤
      (∫ p : ℂ × ℂ, ‖diskGreenKernel c ρ hρ p.1 p.2‖^2
        ∂(volume.restrict (ball c ρ)).prod (volume.restrict (ball c ρ))) ^ (1/2 : ℝ) *
          (∫ z in ball c ρ, ‖f z‖^2) := by
  have h := abs_diskGreenCovariance_le_diskL2 c ρ hρ f f
  have he : ((∫ z in ball c ρ, ‖f z‖^2)*(∫ z in ball c ρ, ‖f z‖^2)) ^ (1/2 : ℝ) =
      (∫ z in ball c ρ, ‖f z‖^2) := by
    rw [← Real.sqrt_eq_rpow, ← sq, Real.sqrt_sq_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  rwa [he] at h

/-- Outer Green-potential pairings of tests are integrable. -/
theorem integrable_diskGreenPotential_test (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (f g : TestFn) :
    Integrable (fun z => f z*(∫ w in ball c ρ, diskGreenKernel c ρ hρ z w*g w))
      (volume.restrict (ball c ρ)) := by
  convert (integrable_diskGreenTestPair c ρ hρ f g).integral_prod_left using 1
  funext z
  rw [← integral_const_mul]
  ring

/-- The literal Green covariance is additive in its first test. -/
theorem diskGreenCovariance_add_left (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (f g h : TestFn) :
    diskGreenCovariance c ρ hρ (f+g) h =
      diskGreenCovariance c ρ hρ f h+diskGreenCovariance c ρ hρ g h := by
  simp only [diskGreenCovariance, FunLike.coe_add, Pi.add_apply, add_mul]
  exact integral_add (integrable_diskGreenPotential_test c ρ hρ f h)
    (integrable_diskGreenPotential_test c ρ hρ g h)

/-- The literal Green covariance is real-linear in its first test. -/
theorem diskGreenCovariance_smul_left (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (a : ℝ) (f g : TestFn) :
    diskGreenCovariance c ρ hρ (a • f) g = a*diskGreenCovariance c ρ hρ f g := by
  simp only [diskGreenCovariance, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul _ _

/-- Global tests vanishing on the disk have zero Green covariance. -/
theorem diskGreenCovariance_eq_zero_of_eqOn_zero (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (f g : TestFn) (hf : EqOn f 0 (ball c ρ)) : diskGreenCovariance c ρ hρ f g = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro z hz
  exact hf hz ▸ zero_mul _

/-- Symmetry holds for the literal zero-extended Green kernel. -/
theorem diskGreenKernel_symm (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (z w : ℂ) :
    diskGreenKernel c ρ hρ z w = diskGreenKernel c ρ hρ w z := by
  by_cases h : z ∈ ball c ρ ∧ w ∈ ball c ρ ∧ z ≠ w
  · have h' : w ∈ ball c ρ ∧ z ∈ ball c ρ ∧ w ≠ z := ⟨h.2.1, h.1, h.2.2.symm⟩
    rw [diskGreenKernel, diskGreenKernel, ite_eq_left h, ite_eq_left h', norm_div, norm_div,
      norm_mul, norm_mul, norm_sub_rev w z]
    conv_rhs => arg 1; arg 1; arg 1; equals star (ρ^2-(z-c)*star (w-c)) =>
      simp only [Complex.star_def, map_sub, map_pow, map_mul, Complex.conj_conj, Complex.conj_ofReal]
      ring
    rw [norm_star]
  · have h' : ¬ (w ∈ ball c ρ ∧ z ∈ ball c ρ ∧ w ≠ z) := by
      rintro ⟨hw, hz, hzw⟩
      exact h ⟨hz, hw, hzw.symm⟩
    simp only [diskGreenKernel, h, h', ↓reduceIte]

/-- Fubini and kernel symmetry give symmetry of the literal covariance
`DOZZ.diskGreenCovariance`. -/
theorem diskGreenCovariance_symm (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (f g : TestFn) :
    diskGreenCovariance c ρ hρ f g = diskGreenCovariance c ρ hρ g f := by
  rw [diskGreenCovariance_eq_product, diskGreenCovariance_eq_product]
  trans ∫ p : ℂ × ℂ, g p.2*diskGreenKernel c ρ hρ p.2 p.1*f p.1
    ∂(volume.restrict (ball c ρ)).prod (volume.restrict (ball c ρ))
  · apply integral_congr_ae
    exact ae_of_all _ (fun p => by
      simp [diskGreenKernel_symm c ρ hρ p.1 p.2]
      ring)
  exact integral_prod_swap
   
    (fun p => g p.1*diskGreenKernel c ρ hρ p.1 p.2*f p.2)

end DOZZ.Proofs

section

/-!
# Gaussian Bochner integrals in the given L² space

The closed linear span of one jointly Gaussian family remains Gaussian. Hilbert projections
keep deterministic integrals in that span. Scalar product Fubini identifies the resulting
representative with the literal samplewise integral used in the off-center decomposition.
-/

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set
open scoped Topology _root_.ENNReal _root_.NNReal
namespace DOZZ.Proofs
variable {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The closed Gaussian linear space generated by a jointly Gaussian L² family. -/
def gaussianHilbertSpan (Z : T → Lp ℝ 2 P) : Submodule ℝ (Lp ℝ 2 P) :=
  (Submodule.span ℝ (range Z)).topologicalClosure

omit [IsProbabilityMeasure P] in
/-- Every algebraic finite combination in a Gaussian linear space has Gaussian law. -/
theorem hasGaussianLaw_of_mem_span {Z : T → Lp ℝ 2 P}
    (hZ : IsGaussianProcess (fun t => ⇑(Z t)) P) (U : Lp ℝ 2 P)
    (hU : U ∈ Submodule.span ℝ (range Z)) : HasGaussianLaw U P := by
  classical
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hU
  have he : U = ∑ i : a.support, a i • Z i := by
    rw [← ha]
    simpa only [Finsupp.sum] using (Finset.sum_coe_sort a.support _).symm
  exact he ▸ (gaussianProcess_linearCombination hZ a.support _).congr
    (coeFn_L2_linearCombination _ _).symm

/-- Arbitrary families in one closed Gaussian linear space remain jointly Gaussian. -/
theorem isGaussianProcess_of_mem_gaussianHilbertSpan {S : Type*} {Z : T → Lp ℝ 2 P}
    (hZ : IsGaussianProcess (fun t => ⇑(Z t)) P) (U : S → Lp ℝ 2 P)
    (hU : ∀ s, U s ∈ gaussianHilbertSpan Z) :
    IsGaussianProcess (fun s => ⇑(U s)) P := by
  classical
  refine ⟨fun I => ?_⟩
  apply hasGaussianLaw_pi_of_linearCombinations
  · intro i
    exact (Lp.aestronglyMeasurable _).aemeasurable
  · have hasGaussianLaw_of_mem_gaussianHilbertSpan (U : Lp ℝ 2 P) (hU : U ∈ gaussianHilbertSpan Z) :
        HasGaussianLaw U P := by
      obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp hU
      exact hasGaussianLaw_of_tendsto_L2 (fun n => hasGaussianLaw_of_mem_span hZ _ (hu n)) ht
    intro a
    have hmem : (∑ i : I, a i • U i) ∈ gaussianHilbertSpan Z :=
      Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hU i))
    exact (hasGaussianLaw_of_mem_gaussianHilbertSpan _ hmem).congr
      (coeFn_L2_linearCombination a _)

omit [IsProbabilityMeasure P] in
/-- A coordinate belongs to the Gaussian linear space it generates. -/
theorem mem_gaussianHilbertSpan (Z : T → Lp ℝ 2 P) (t : T) :
    Z t ∈ gaussianHilbertSpan Z :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self t))

/-- A closed linear subspace contains Bochner integrals for every finite measure. -/
theorem integral_mem_closedSubmodule {A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure A) [IsFiniteMeasure μ] (K : Submodule ℝ E)
    (hK : IsClosed (K : Set E)) (F : A → E) (hF : Integrable F μ)
    (hmem : ∀ᵐ a ∂μ, F a ∈ K) : (∫ a, F a ∂μ) ∈ K := by
  by_cases hμ : μ = 0
  · simp [hμ, integral_zero_measure]
  · let _ : NeZero μ := ⟨hμ⟩
    have h := K.smul_mem (μ.real univ) (K.convex.average_mem hK hmem hF)
    rwa [measure_smul_average] at h

omit [IsProbabilityMeasure P] in
/-- Finite-measure integrals stay in the closed Gaussian linear space. -/
theorem integral_mem_gaussianHilbertSpan {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsFiniteMeasure μ] (Z : T → Lp ℝ 2 P) (F : A → Lp ℝ 2 P)
    (hF : Integrable F μ) (hmem : ∀ᵐ a ∂μ, F a ∈ gaussianHilbertSpan Z) :
    (∫ a, F a ∂μ) ∈ gaussianHilbertSpan Z :=
  integral_mem_closedSubmodule μ _ (Submodule.isClosed_topologicalClosure _) F hF hmem

/-- Means of L² Bochner integrals commute with integration over the deterministic parameter. -/
theorem integral_mean_L2_integral {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (F : A → Lp ℝ 2 P) (hF : Integrable F μ) :
    (∫ ω, (∫ a, F a ∂μ) ω ∂P) = ∫ a, ∫ ω, F a ω ∂P ∂μ := by
  simp_rw [integral_eq_inner_one]
  let V := Lp.const 2 P (1 : ℝ)
  have hi := ((innerSL ℝ V).integral_comp_comm hF).symm
  simpa [real_inner_comm] using hi

/-- Centering passes from the deterministic parameter family to its L² integral. -/
theorem integral_mean_L2_integral_eq_zero {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (F : A → Lp ℝ 2 P) (hF : Integrable F μ)
    (hzero : ∀ᵐ a ∂μ, (∫ ω, F a ω ∂P) = 0) :
    (∫ ω, (∫ a, F a ∂μ) ω ∂P) = 0 := by
  exact integral_mean_L2_integral μ F hF ▸ integral_eq_zero_of_ae hzero

/-- Covariance passes through a centered L² integral. -/
theorem covariance_L2_integral_left {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (F : A → Lp ℝ 2 P) (hF : Integrable F μ) (V : Lp ℝ 2 P)
    (hzero : ∀ a, (∫ ω, F a ω ∂P) = 0) :
    covariance (⇑(∫ a, F a ∂μ)) V P = ∫ a, covariance (F a) V P ∂μ := by
  rw [covariance_L2_eq, integral_mean_L2_integral_eq_zero μ F hF
    (Eventually.of_forall hzero), zero_mul, sub_zero]
  simp_rw [covariance_L2_eq, hzero, zero_mul, sub_zero]
  have hi := ((innerSL ℝ V).integral_comp_comm hF).symm
  simpa [real_inner_comm] using hi

/-- Closed Hilbert subspaces contain Bochner integrals for arbitrary measures. -/
theorem integral_mem_closedHilbertSubmodule {A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure A) (K : Submodule ℝ E) (hK : IsClosed (K : Set E))
    (F : A → E) (hF : Integrable F μ) (hmem : ∀ᵐ a ∂μ, F a ∈ K) :
    (∫ a, F a ∂μ) ∈ K := by
  let _ : CompleteSpace K := hK.completeSpace_coe
  have hcomm := K.starProjection.integral_comp_comm hF
  rw [integral_congr_ae (by
    filter_upwards [hmem] with a ha
    exact Submodule.starProjection_eq_self_iff.mpr ha)] at hcomm
  have hm := K.starProjection_apply_mem (∫ a, F a ∂μ)
  rwa [← hcomm] at hm

/-- Circles and smooth tests lifted into their original probability space's L². -/
def gffStructureL2Family (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) :
    (ℂ × ℝ) ⊕ TestFn → Lp ℝ 2 P :=
  Sum.elim (circleAverageL2 hc) (fun f => (equatorGFF_test_memLp X hX f).toLp (fun ω => X ω f))

omit [IsProbabilityMeasure P] in
/-- Coordinatewise agreement of the lifted family with the actual circle/test family. -/
theorem gffStructureL2Family_ae_eq (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (j : (ℂ × ℝ) ⊕ TestFn) :
    gffStructureL2Family X Xc hX hc j =ᵐ[P]
      Sum.elim (fun p ω => Xc ω p.1 p.2) (fun f ω => X ω f) j := by
  cases j with
  | inl p => exact circleAverageL2_ae_eq hc p
  | inr f => exact MemLp.coeFn_toLp (equatorGFF_test_memLp X hX f)

omit [IsProbabilityMeasure P] in
/-- The given-space lifted family is jointly Gaussian. -/
theorem gffStructureL2Family_isGaussianProcess (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) :
    IsGaussianProcess (fun j => ⇑(gffStructureL2Family X Xc hX hc j)) P :=
  (circleAverage_tests_isGaussianProcess X Xc hX hc).congr
    (fun j => (gffStructureL2Family_ae_eq X Xc hX hc j).symm)

omit [IsProbabilityMeasure P] in
/-- Scalar multiplication commutes with expectation of an L² representative. -/
theorem integral_mean_L2_smul (a : ℝ) (U : Lp ℝ 2 P) :
    (∫ ω, (a • U) ω ∂P) = a * (∫ ω, U ω ∂P) := by
  exact integral_congr_ae (Lp.coeFn_smul a U) ▸ integral_const_mul a U

omit [IsProbabilityMeasure P] in
/-- Scalar multiplication commutes with covariance of L² representatives. -/
theorem covariance_L2_smul_left (a : ℝ) (U V : Lp ℝ 2 P) :
    covariance (⇑(a • U)) V P = a * covariance U V P := by
  rw [covariance_congr_ae (Lp.coeFn_smul a U) (EventuallyEq.rfl : (⇑V) =ᵐ[P] V)]
  exact covariance_const_mul_left a

/-- On a probability space, the L¹ norm of an L² representative is bounded by its L² norm. -/
theorem integral_norm_L2_le (U : Lp ℝ 2 P) : (∫ ω, ‖U ω‖ ∂P) ≤ ‖U‖ := by
  rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable U),
    ← eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable U), Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp U).ne_top (eLpNorm_le_eLpNorm_of_exponent_le
    (by norm_num))

/-- The representative of the L² Bochner integral agrees almost surely with integration of
any jointly measurable coordinate representatives. -/
theorem L2_integral_ae_eq_integral {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [SFinite μ] (F : A → Lp ℝ 2 P) (hF : Integrable F μ)
    (f : A → Ω → ℝ) (hm : AEStronglyMeasurable (Function.uncurry f) (μ.prod P))
    (heq : ∀ a, (⇑(F a)) =ᵐ[P] f a) :
    (⇑(∫ a, F a ∂μ)) =ᵐ[P] fun ω => ∫ a, f a ω ∂μ := by
  /- A jointly measurable representative of an integrable L²-valued family is product
integrable. This proves the Fubini premise rather than assuming it. -/
  have hi : Integrable (Function.uncurry f) (μ.prod P) := by
    apply (integrable_prod_iff hm).mpr
    refine ⟨Eventually.of_forall (fun a => ((Lp.memLp (F a)).integrable (by norm_num)).congr (heq a)), ?_⟩
    apply hF.norm.mono' hm.norm.integral_prod_right'
    apply Eventually.of_forall
    intro a
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun ω => norm_nonneg (f a ω)))]
    exact le_of_eq_of_le (integral_congr_ae ((heq a).fun_comp norm).symm) (integral_norm_L2_le _)
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
    ((Lp.memLp _).integrable (by norm_num)) hi.integral_prod_right
  intro s hs hPs
  rw [← L2.inner_indicatorConstLp_one hs hPs.ne]
  let V := indicatorConstLp 2 hs hPs.ne (1 : ℝ)
  have hcomm := (innerSL ℝ V).integral_comp_comm hF
  change (∫ a, inner ℝ V (F a) ∂μ) = inner ℝ V _ at hcomm
  rw [← hcomm]
  have hsection a : inner ℝ V (F a) = ∫ ω in s, f a ω ∂P := by
    rw [L2.inner_indicatorConstLp_one hs hPs.ne]
    exact integral_congr_ae (ae_restrict_of_ae (heq a))
  simp_rw [hsection]
  exact integral_integral_swap (hi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))

end DOZZ.Proofs

end
