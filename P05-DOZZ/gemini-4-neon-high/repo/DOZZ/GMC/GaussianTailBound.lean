/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import DOZZ.GMC.FiniteGaussianTilt
public import DOZZ.GMC.FiniteChaosMean

/-! Exponential Markov bounds for centered one-dimensional Gaussian tails. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace DOZZ.Proofs

private lemma gaussianReal_upper_tail_bound (v : ℝ≥0) (b : ℝ) (hv : 0 < v) (hb : 0 ≤ b) :
    gaussianReal 0 v (Set.Ioi b) ≤ ENNReal.ofReal (Real.exp (-b ^ 2 / (2 * (v : ℝ)))) := by
  let s : ℝ := b / (v : ℝ)
  have hvR : 0 < (v : ℝ) := hv
  have hs : 0 ≤ s := div_nonneg hb hvR.le
  have hlin : (∫⁻ x, ENNReal.ofReal (Real.exp (s * x)) ∂gaussianReal 0 v) =
      ENNReal.ofReal (Real.exp ((v : ℝ) * s ^ 2 / 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal s)
      (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    congr 1; change mgf id (gaussianReal 0 v) s = _; rw [mgf_id_gaussianReal]; simp
  calc gaussianReal 0 v (Set.Ioi b)
      ≤ gaussianReal 0 v {x | ENNReal.ofReal (Real.exp (s * b)) ≤ ENNReal.ofReal (Real.exp (s * x))} :=
        measure_mono fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx.le hs))
    _ ≤ (∫⁻ x, ENNReal.ofReal (Real.exp (s * x)) ∂gaussianReal 0 v) / ENNReal.ofReal (Real.exp (s * b)) :=
        meas_ge_le_lintegral_div (by fun_prop) (by simp [Real.exp_pos]) (by simp)
    _ = ENNReal.ofReal (Real.exp (-b ^ 2 / (2 * (v : ℝ)))) := by
        rw [hlin, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
        congr 2; dsimp [s]; field_simp; ring

/-- Chernoff's lower-tail bound for a centered Gaussian; obtained by symmetry from the upper-tail
bound. -/
theorem gaussianReal_lower_tail_bound (v : ℝ≥0) (b : ℝ) (hv : 0 < v) (hb : b ≤ 0) :
    gaussianReal 0 v (Set.Iio b) ≤ ENNReal.ofReal (Real.exp (-b ^ 2 / (2 * (v : ℝ)))) := by
  have hset : (fun x : ℝ => -x) ⁻¹' Set.Ioi (-b) = Set.Iio b := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]; constructor <;> intro h <;> linarith
  calc gaussianReal 0 v (Set.Iio b)
      = (gaussianReal 0 v).map (fun x : ℝ => -x) (Set.Ioi (-b)) := by
        rw [Measure.map_apply (by fun_prop) measurableSet_Ioi, hset]
    _ = gaussianReal 0 v (Set.Ioi (-b)) := by rw [gaussianReal_map_neg]; simp
    _ ≤ ENNReal.ofReal (Real.exp (-(-b) ^ 2 / (2 * (v : ℝ)))) :=
        gaussianReal_upper_tail_bound v (-b) hv (neg_nonneg.2 hb)
    _ = _ := by congr 4; ring

/-- A finite Wick tilt shifts a Gaussian barrier coordinate by the covariance pairing; the
barrier-violation expectation is bounded by the Gaussian Chernoff tail of that shifted coordinate.
This form includes the two-root tilt used in the mixed-cutoff GMC kernel. -/
theorem finite_gaussian_tilt_barrier_tail_bound
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ)
    (hZ : IsCenteredJointlyGaussian P Z) (tilt : ι → ℝ) (j : ι) (b : ℝ)
    (hgap : ∑ k, gaussianCovariance P (fun ω => Z ω j) (fun ω => Z ω k) * tilt k < b)
    (hv : 0 < gaussianVariance P (fun ω => Z ω j)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp
        ((∑ k, tilt k * Z ω k) -
          (∑ k, ∑ l, tilt k * gaussianCovariance P (fun ω => Z ω k) (fun ω => Z ω l) * tilt l) / 2)) *
      (Set.indicator {ω | b < Z ω j} (fun _ => (1 : ℝ≥0∞)) ω) ∂P ≤
        ENNReal.ofReal (Real.exp
          (-(b - ∑ k, gaussianCovariance P (fun ω => Z ω j) (fun ω => Z ω k) * tilt k) ^ 2 /
            (2 * gaussianVariance P (fun ω => Z ω j)))) := by
  classical
  obtain ⟨v, hmap, _, hvar⟩ := coordinate_mean_variance P Z hZ j
  let m : ℝ := ∑ k, gaussianCovariance P (fun ω => Z ω j) (fun ω => Z ω k) * tilt k
  let ev : (ι → ℝ) → ℝ≥0∞ := fun z => if b < z j then 1 else 0
  have hTilt := finite_gaussian_tilt P Z hZ tilt ev
    (Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply j)) measurable_const measurable_const)
  have hEq : (∫⁻ ω, ENNReal.ofReal (Real.exp ((∑ k, tilt k * Z ω k) -
        (∑ k, ∑ l, tilt k * gaussianCovariance P (fun ω => Z ω k) (fun ω => Z ω l) * tilt l) / 2)) *
        Set.indicator {ω | b < Z ω j} (fun _ => (1 : ℝ≥0∞)) ω ∂P) =
      gaussianReal 0 v (Set.Ioi (b - m)) := by
    calc _ = ∫⁻ ω, ENNReal.ofReal (Real.exp ((∑ k, tilt k * Z ω k) -
            (∑ k, ∑ l, tilt k * gaussianCovariance P (fun ω => Z ω k) (fun ω => Z ω l) * tilt l) / 2)) * ev (Z ω) ∂P :=
          lintegral_congr fun ω => by simp [ev, Set.indicator]
      _ = ∫⁻ ω, ev (fun k => Z ω k + ∑ l, gaussianCovariance P (fun ω => Z ω k) (fun ω => Z ω l) * tilt l) ∂P := hTilt
      _ = ∫⁻ ω, ((fun ω => Z ω j) ⁻¹' Set.Ioi (b - m)).indicator 1 ω ∂P := lintegral_congr fun ω => by
          change (if b < Z ω j + m then (1 : ℝ≥0∞) else 0) = if b - m < Z ω j then 1 else 0
          by_cases h : b < Z ω j + m
          · simp [h, show b - m < Z ω j by linarith]
          · simp [h, show ¬ b - m < Z ω j by linarith]
      _ = P.map (fun ω => Z ω j) (Set.Ioi (b - m)) := by
          rw [lintegral_indicator_one₀ ((hZ.2.1 j).nullMeasurableSet_preimage measurableSet_Ioi),
            Measure.map_apply_of_aemeasurable (hZ.2.1 j) measurableSet_Ioi]
      _ = gaussianReal 0 v (Set.Ioi (b - m)) := by rw [hmap]
  rw [hEq, hvar]
  exact gaussianReal_upper_tail_bound v (b - m) (by exact_mod_cast (show 0 < (v : ℝ) by rw [← hvar]; exact hv)) (sub_pos.2 hgap).le

/-- The finite Gaussian tilt corresponding to two equal-charge roots. -/
def twoRootTilt {ι : Type*} [DecidableEq ι] (root₁ root₂ : ι) (g : ℝ) : ι → ℝ :=
  fun i => if i = root₁ then g else if i = root₂ then g else 0

private lemma twoRootTilt_eq_add {ι : Type*} [DecidableEq ι] {root₁ root₂ : ι} (h₁₂ : root₁ ≠ root₂) (g : ℝ) (i : ι) :
    twoRootTilt root₁ root₂ g i = (if i = root₁ then g else 0) + (if i = root₂ then g else 0) := by
  by_cases h1 : i = root₁
  · subst h1; simp [twoRootTilt, h₁₂]
  · by_cases h2 : i = root₂
    · subst h2; simp [twoRootTilt, h1]
    · simp [twoRootTilt, h1, h2]

/-- The Wick product of two root exponentials is the common two-root Gaussian tilt density,
multiplied by the deterministic exponential of the cross covariance. -/
theorem finite_gaussian_two_root_wick_tilt_integral_identity
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ)
    (root₁ root₂ : ι) (h₁₂ : root₁ ≠ root₂) (g : ℝ) (B : Ω → ℝ≥0∞) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (g * Z ω root₁ - g ^ 2 / 2 * gaussianVariance P (fun ω => Z ω root₁))) *
      ENNReal.ofReal (Real.exp (g * Z ω root₂ - g ^ 2 / 2 * gaussianVariance P (fun ω => Z ω root₂))) * B ω ∂P =
      ENNReal.ofReal (Real.exp (g ^ 2 * gaussianCovariance P (fun ω => Z ω root₁) (fun ω => Z ω root₂))) *
        ∫⁻ ω, ENNReal.ofReal (Real.exp
          ((∑ i, twoRootTilt root₁ root₂ g i * Z ω i) -
            (∑ i, ∑ j, twoRootTilt root₁ root₂ g i *
              gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) * twoRootTilt root₁ root₂ g j) / 2)) * B ω ∂P := by
  have hcovsym : gaussianCovariance P (fun ω => Z ω root₁) (fun ω => Z ω root₂) =
      gaussianCovariance P (fun ω => Z ω root₂) (fun ω => Z ω root₁) :=
    integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  have hquad : (∑ i, ∑ j, twoRootTilt root₁ root₂ g i * gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) *
        twoRootTilt root₁ root₂ g j) =
      g ^ 2 * gaussianVariance P (fun ω => Z ω root₁) + 2 * g ^ 2 * gaussianCovariance P (fun ω => Z ω root₁) (fun ω => Z ω root₂) +
      g ^ 2 * gaussianVariance P (fun ω => Z ω root₂) := by
    simp_rw [twoRootTilt_eq_add h₁₂]; simp only [Finset.sum_add_distrib, add_mul, mul_add]
    simp [Finset.sum_ite_eq', gaussianVariance, hcovsym]; ring
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun ω => ?_
  have hlin : (∑ i, twoRootTilt root₁ root₂ g i * Z ω i) = g * Z ω root₁ + g * Z ω root₂ := by
    simp_rw [twoRootTilt_eq_add h₁₂, add_mul]; simp [Finset.sum_add_distrib, Finset.sum_ite_eq']
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, ← Real.exp_add]
  congr 3; rw [hlin, hquad]; ring

/-- Once the barrier slope exceeds the tilted mean slope, Gaussian tails decay exponentially
uniformly when the variance is at most linear in the scale. -/
theorem gaussian_barrier_tail_rate
    (a g C m v k : ℝ) (hgap : g < a) (hk : 0 < k)
    (hC : C ≤ (a - g) * k / 2) (hmean : m ≤ g * k + C) (hv : 0 < v) (hvUpper : v ≤ 2 * k) :
    Real.exp (-((a * k - m) ^ 2) / (2 * v)) ≤ Real.exp (-((a - g) ^ 2 * k / 16)) := by
  have hdist : (a - g) * k / 2 ≤ a * k - m := by linarith
  have hquad : (a - g) ^ 2 * k / 16 ≤ (a * k - m) ^ 2 / (2 * v) := (le_div_iff₀ (by positivity)).2 <|
    calc ((a - g) ^ 2 * k / 16) * (2 * v) ≤ ((a - g) ^ 2 * k / 16) * (4 * k) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ((a - g) * k / 2) ^ 2 := by ring
      _ ≤ (a * k - m) ^ 2 := pow_le_pow_left₀ (by positivity) hdist 2
  rw [neg_div]; exact Real.exp_le_exp.2 (neg_le_neg hquad)

/-- A one-root Wick tilt has an exponentially small coarse-scale barrier tail when the tilted
mean and variance differ from their linear scale asymptotics by a bounded amount. This is the
uniform estimate used for the discarded mass in the good/bad circle construction. -/
theorem finite_gaussian_tilt_coarse_barrier_tail_rate
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ)
    (hZ : IsCenteredJointlyGaussian P Z) (fine coarse : ι)
    (k g a C : ℝ) (hg : 0 < g) (hga : g < a) (hk : 0 < k) (hCk : C < k)
    (hvar : |gaussianVariance P (fun ω => Z ω coarse) - k| ≤ C)
    (hcov : |gaussianCovariance P (fun ω => Z ω coarse) (fun ω => Z ω fine) - k| ≤ C)
    (hgapScale : g * C ≤ (a - g) * k / 2) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (g * Z ω fine - g ^ 2 / 2 * gaussianVariance P (fun ω => Z ω fine))) *
      (Set.indicator {ω | a * k < Z ω coarse} (fun _ => (1 : ℝ≥0∞)) ω) ∂P ≤
      ENNReal.ofReal (Real.exp (-((a - g) ^ 2 * k / 16))) := by
  classical
  have hmean : g * gaussianCovariance P (fun ω => Z ω coarse) (fun ω => Z ω fine) ≤ g * k + g * C := by
    have := mul_le_mul_of_nonneg_left (show gaussianCovariance P (fun ω => Z ω coarse) (fun ω => Z ω fine) ≤ k + C by
      linarith [(abs_le.1 hcov).2]) hg.le
    linarith
  have hgap : g * gaussianCovariance P (fun ω => Z ω coarse) (fun ω => Z ω fine) < a * k := by
    linarith [mul_pos (sub_pos.2 hga) hk]
  have hv : 0 < gaussianVariance P (fun ω => Z ω coarse) := by linarith [(abs_le.1 hvar).1]
  have hvU : gaussianVariance P (fun ω => Z ω coarse) ≤ 2 * k := by linarith [(abs_le.1 hvar).2]
  let tilt : ι → ℝ := fun l => if l = fine then g else 0
  have htail := finite_gaussian_tilt_barrier_tail_bound P Z hZ tilt coarse (a * k)
    (by simpa [tilt, mul_comm] using hgap) hv
  have hEq : (∫⁻ ω, ENNReal.ofReal (Real.exp (g * Z ω fine - g ^ 2 / 2 * gaussianVariance P (fun ω => Z ω fine))) *
        Set.indicator {ω | a * k < Z ω coarse} (fun _ => (1 : ℝ≥0∞)) ω ∂P) =
      ∫⁻ ω, ENNReal.ofReal (Real.exp ((∑ l, tilt l * Z ω l) -
        (∑ l, ∑ j, tilt l * gaussianCovariance P (fun ω => Z ω l) (fun ω => Z ω j) * tilt j) / 2)) *
        Set.indicator {ω | a * k < Z ω coarse} (fun _ => (1 : ℝ≥0∞)) ω ∂P :=
    lintegral_congr fun ω => by congr 3; simp [tilt, gaussianVariance]; ring
  rw [hEq]
  refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
  have hshift : (∑ l, gaussianCovariance P (fun ω => Z ω coarse) (fun ω => Z ω l) * tilt l) =
      g * gaussianCovariance P (fun ω => Z ω coarse) (fun ω => Z ω fine) := by simp [tilt, mul_comm]
  rw [hshift]
  exact gaussian_barrier_tail_rate a g (g * C) _ _ k hga hk hgapScale hmean hv hvU

/-- The exponential barrier tail appearing in the good/bad construction is summable in the
integer scale whenever its rate is positive. -/
theorem summable_gaussian_barrier_tail (c : ℝ) (hc : 0 < c) :
    Summable (fun k : ℕ => Real.exp (-c * (k : ℝ))) := by
  convert summable_geometric_of_lt_one (Real.exp_nonneg (-c)) (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)) using 1
  funext k; rw [← Real.exp_nat_mul]; ring_nf

/-- A pair of Wick roots restricted to the good coarse barrier has the expected spatial power
bound once the admissible covariance errors are small relative to scale. The two-root tilt tail
and the logarithmic cross-covariance estimate enter separately, matching the good-mass second
moment calculation. -/
theorem finite_gaussian_wick_pair_good_barrier_power_bound
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ)
    (hZ : IsCenteredJointlyGaussian P Z)
    (root₁ root₂ coarse : ι) (h₁₂ : root₁ ≠ root₂)
    (g a C η k d ρ κ : ℝ)
    (hg : 0 < g) (hga : a < 2 * g) (hk : 0 < k) (hη : 0 < η) (hη1 : η < 1)
    (hCsmall : C ≤ η * k) (hoffset : 2 * g * C + 1 ≤ η * (2 * g - a) * k)
    (hvar : |gaussianVariance P (fun ω => Z ω coarse) - k| ≤ C)
    (hcov₁ : |gaussianCovariance P (fun ω => Z ω coarse) (fun ω => Z ω root₁) - k| ≤ C)
    (hcov₂ : |gaussianCovariance P (fun ω => Z ω coarse) (fun ω => Z ω root₂) - k| ≤ C)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hd : 0 < d) (hdρ : d ≤ ρ)
    (hcov : gaussianCovariance P (fun ω => Z ω root₁) (fun ω => Z ω root₂) ≤ Real.log (1 / ρ) + C)
    (hfloor : Real.log (1 / ρ) - 1 < k) (hκ : 0 ≤ κ)
    (hκrate : g ^ 2 - ((1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η))) ≤ κ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (g * Z ω root₁ - g ^ 2 / 2 * gaussianVariance P (fun ω => Z ω root₁))) *
      ENNReal.ofReal (Real.exp (g * Z ω root₂ - g ^ 2 / 2 * gaussianVariance P (fun ω => Z ω root₂))) *
      Set.indicator {ω | Z ω coarse ≤ a * k} (fun _ => (1 : ℝ≥0∞)) ω ∂P ≤
      ENNReal.ofReal ((Real.exp (g ^ 2 * C +
        ((1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η)))) * d ^ (-κ))) := by
  classical
  let tilt : ι → ℝ := twoRootTilt root₁ root₂ g
  let m : ℝ := ∑ i, gaussianCovariance P (fun ω => Z ω coarse) (fun ω => Z ω i) * tilt i
  let θ : ℝ := (1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η))
  have hm : m = g * gaussianCovariance P (fun ω => Z ω coarse) (fun ω => Z ω root₁) +
      g * gaussianCovariance P (fun ω => Z ω coarse) (fun ω => Z ω root₂) := by
    dsimp [m, tilt]; simp_rw [twoRootTilt_eq_add h₁₂, mul_add]
    simp [Finset.sum_add_distrib, Finset.sum_ite_eq']; ring
  have hmLower : 2 * g * k - 2 * g * C ≤ m := by
    rw [hm]; nlinarith [(abs_le.1 hcov₁).1, (abs_le.1 hcov₂).1]
  have hvarU : gaussianVariance P (fun ω => Z ω coarse) ≤ (1 + η) * k := by linarith [(abs_le.1 hvar).2]
  have hv : 0 < gaussianVariance P (fun ω => Z ω coarse) := by
    have : η * k < 1 * k := mul_lt_mul_of_pos_right hη1 hk
    linarith [(abs_le.1 hvar).1]
  have hgap : (1 - η) * (2 * g - a) * k ≤ m - (a * k + 1) := by nlinarith
  have hgapTail : a * k + 1 < m := by nlinarith [mul_pos (mul_pos (sub_pos.2 hη1) (sub_pos.2 hga)) hk]
  obtain ⟨v, hmap, _, hv_eq⟩ := coordinate_mean_variance P Z hZ coarse
  let ev : (ι → ℝ) → ℝ≥0∞ := fun z => if z coarse < a * k + 1 then 1 else 0
  have hTilt := finite_gaussian_tilt P Z hZ tilt ev
    (Measurable.ite (measurableSet_lt (measurable_pi_apply coarse) measurable_const) measurable_const measurable_const)
  have hlower : ∫⁻ ω, ENNReal.ofReal (Real.exp ((∑ i, tilt i * Z ω i) -
        (∑ i, ∑ j, tilt i * gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) * tilt j) / 2)) *
        Set.indicator {ω | Z ω coarse ≤ a * k} (fun _ => (1 : ℝ≥0∞)) ω ∂P ≤
      ENNReal.ofReal (Real.exp (-θ * k)) := by
    have hle1 : ∫⁻ ω, ENNReal.ofReal (Real.exp ((∑ i, tilt i * Z ω i) -
          (∑ i, ∑ j, tilt i * gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) * tilt j) / 2)) *
          Set.indicator {ω | Z ω coarse ≤ a * k} (fun _ => (1 : ℝ≥0∞)) ω ∂P ≤
        gaussianReal 0 v (Set.Iio (a * k + 1 - m)) := by
      calc _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp ((∑ i, tilt i * Z ω i) -
              (∑ i, ∑ j, tilt i * gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) * tilt j) / 2)) * ev (Z ω) ∂P :=
            lintegral_mono fun ω => mul_le_mul_right (by
              change (if Z ω coarse ≤ a * k then (1 : ℝ≥0∞) else 0) ≤ if Z ω coarse < a * k + 1 then 1 else 0
              by_cases h : Z ω coarse ≤ a * k
              · simp [h, show Z ω coarse < a * k + 1 by linarith]
              · simp [h]) _
        _ = ∫⁻ ω, ev (fun i => Z ω i + ∑ j, gaussianCovariance P (fun ω => Z ω i) (fun ω => Z ω j) * tilt j) ∂P := hTilt
        _ = ∫⁻ ω, ((fun ω => Z ω coarse) ⁻¹' Set.Iio (a * k + 1 - m)).indicator 1 ω ∂P := lintegral_congr fun ω => by
            change (if Z ω coarse + m < a * k + 1 then (1 : ℝ≥0∞) else 0) = if Z ω coarse < a * k + 1 - m then 1 else 0
            by_cases h : Z ω coarse + m < a * k + 1
            · simp [h, show Z ω coarse < a * k + 1 - m by linarith]
            · simp [h, show ¬ Z ω coarse < a * k + 1 - m by linarith]
        _ = gaussianReal 0 v (Set.Iio (a * k + 1 - m)) := by
            rw [lintegral_indicator_one₀ ((hZ.2.1 coarse).nullMeasurableSet_preimage measurableSet_Iio),
              ← Measure.map_apply_of_aemeasurable (hZ.2.1 coarse) measurableSet_Iio, hmap]
    refine hle1.trans ((gaussianReal_lower_tail_bound v (a * k + 1 - m)
      (by exact_mod_cast (show 0 < (v : ℝ) by rw [← hv_eq]; exact hv)) (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [← hv_eq, Real.exp_le_exp, show -(a * k + 1 - m) ^ 2 / (2 * gaussianVariance P (fun ω => Z ω coarse)) =
        -((m - (a * k + 1)) ^ 2 / (2 * gaussianVariance P (fun ω => Z ω coarse))) by ring]
    have hq : θ * k ≤ (m - (a * k + 1)) ^ 2 / (2 * gaussianVariance P (fun ω => Z ω coarse)) :=
      (le_div_iff₀ (by positivity)).2 <|
        calc θ * k * (2 * gaussianVariance P (fun ω => Z ω coarse))
            ≤ θ * k * (2 * ((1 + η) * k)) := mul_le_mul_of_nonneg_left (by linarith) (by dsimp [θ]; positivity)
          _ = ((1 - η) * (2 * g - a) * k) ^ 2 := by dsimp [θ]; field_simp
          _ ≤ (m - (a * k + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) hgap 2
    linarith
  rw [finite_gaussian_two_root_wick_tilt_integral_identity P Z root₁ root₂ h₁₂ g]
  refine (mul_le_mul_right hlower _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlogρ : 0 ≤ Real.log (1 / ρ) := Real.log_nonneg ((le_div_iff₀ hρ).2 (by linarith))
  have hlog : Real.log (1 / ρ) ≤ Real.log (1 / d) := Real.log_le_log (by positivity) ((div_le_div_iff₀ hρ hd).2 (by linarith))
  have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
  have hexp : g ^ 2 * gaussianCovariance P (fun ω => Z ω root₁) (fun ω => Z ω root₂) + -θ * k ≤
      g ^ 2 * C + θ + κ * Real.log (1 / d) := by
    have h1 := mul_le_mul_of_nonneg_left hcov (sq_nonneg g)
    have h2 : -θ * k ≤ -θ * (Real.log (1 / ρ) - 1) := mul_le_mul_of_nonpos_left hfloor.le (by linarith)
    have h3 := mul_le_mul_of_nonneg_right hκrate hlogρ
    have h4 := mul_le_mul_of_nonneg_left hlog hκ
    linarith
  refine (Real.exp_le_exp.2 hexp).trans_eq ?_
  rw [Real.exp_add, Real.rpow_def_of_pos hd, one_div, Real.log_inv]; congr 1; ring_nf

/-- A fixed subcritical charge admits a barrier slope whose two-root power is locally integrable.
This is the scalar parameter choice underlying the good-mass construction. -/
theorem exists_fixed_charge_barrier_parameters (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∃ a κ : ℝ, γ < a ∧ a < 2 * γ ∧ κ = γ ^ 2 - (2 * γ - a) ^ 2 / 2 ∧ 0 < κ ∧ κ < 2 := by
  let δ : ℝ := min (γ / 2) ((2 - γ ^ 2 / 2) / (2 * γ + 1))
  have hgap : 0 < 2 - γ ^ 2 / 2 := by nlinarith
  have hδpos : 0 < δ := lt_min (by linarith) (div_pos hgap (by positivity))
  have hδγ : δ ≤ γ / 2 := min_le_left _ _
  have hγδ : γ * δ < 2 - γ ^ 2 / 2 := by
    have h1 : (2 * γ + 1) * δ ≤ 2 - γ ^ 2 / 2 := by
      rw [mul_comm]; exact (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  refine ⟨γ + δ, γ ^ 2 - (2 * γ - (γ + δ)) ^ 2 / 2, by linarith, by linarith, rfl, ?_, ?_⟩
  · nlinarith
  · nlinarith

end DOZZ.Proofs
