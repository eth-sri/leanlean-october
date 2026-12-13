/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.FiniteChaosLaplaceInterpolation
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public noncomputable section

namespace DOZZ.Proofs

open MeasureTheory
open scoped ENNReal NNReal Pointwise

/-! Local integrability of the planar power kernel below its dimension threshold. -/

/-- The local singularity has a uniform finite integral when its center ranges over a compact
set and the integration domain is compact. The bound comes from translating both compact sets
into one fixed ball around the origin. -/
theorem complex_norm_sub_neg_rpow_lintegral_uniform_compacts
    (K L : Set ℂ) (hK : IsCompact K) (hL : IsCompact L)
    (α : ℝ) (hαpos : 0 < α) (hα : α < 2) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ u ∈ K,
      ∫⁻ z in L, ENNReal.ofReal (‖z - u‖ ^ (-α)) ∂volume ≤ C := by
  obtain ⟨R₁, hR₁, hLnorm⟩ := hL.isBounded.exists_pos_norm_lt
  obtain ⟨R₂, hR₂, hKnorm⟩ := hK.isBounded.exists_pos_norm_lt
  let R : ℝ := R₁ + R₂
  have hR : 0 < R := by linarith
  let B : Set ℂ := Metric.closedBall 0 R
  let f : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (‖z‖ ^ (-α))
  have hf : Measurable f := by
    fun_prop
  /- The planar Riesz kernel `‖z‖⁻ᵅ` is locally integrable when its exponent is strictly below
the real dimension two. -/
  have hbase : LocallyIntegrable (fun z : ℂ => ‖z‖ ^ (-α)) volume := by
    refine MeasureTheory.locallyIntegrable_of_norm_le_rpow (E := ℂ) (F := ℝ)
      (μ := volume) (C := 1) (α := α) ?_ ?_ ?_ ?_
    · norm_num
    · exact hα.trans_eq (by norm_num)
    · filter_upwards [] with z
      refine le_of_eq_of_le (abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)) ?_
      simp
    · have hα0 := hαpos.le
      have hpow : Measurable (fun z : ℂ => ‖z‖ ^ α) :=
        (Real.continuous_rpow_const hα0).comp continuous_norm |>.measurable
      have hfun : (fun z : ℂ => ‖z‖ ^ (-α)) =
          fun z => (‖z‖ ^ α)⁻¹ := by
        funext z
        rw [Real.rpow_neg (norm_nonneg z)]
      measurability
  let C : ℝ≥0∞ := ∫⁻ z in B, f z ∂volume
  have hC : C ≠ ∞ := by
    dsimp [C, f]
    rw [← ofReal_integral_eq_lintegral_ofReal (hbase.integrableOn_isCompact (isCompact_closedBall 0 R)) (ae_of_all _ (fun z => Real.rpow_nonneg (norm_nonneg _) _))]
    exact ENNReal.ofReal_ne_top
  refine ⟨C, hC, ?_⟩
  intro u hu
  let e := (· + u)
  have he :=
    MeasureTheory.measurePreserving_add_right volume u
  have hchange :
      ∫⁻ z in L, ENNReal.ofReal (‖z - u‖ ^ (-α)) ∂volume =
        ∫⁻ z in e ⁻¹' L, f z ∂volume := by
    calc
      _ = ∫⁻ z in L, ENNReal.ofReal (‖z - u‖ ^ (-α)) ∂volume.map e := by
            rw [he.map_eq]
      _ = ∫⁻ z in e ⁻¹' L,
            ENNReal.ofReal (‖(z + u) - u‖ ^ (-α)) ∂volume := by
              rw [setLIntegral_map hL.measurableSet (by fun_prop) he.measurable]
    simp [f]
  have hsubset (z : ℂ) (hz : z ∈ e ⁻¹' L) : z ∈ B := by
    have hzu : z + u ∈ L := hz
    have hbound : ‖z‖ ≤ R₁ + R₂ := by
      rw [show ‖z‖ = ‖(z + u) - u‖ by ring]
      apply le_of_lt
      exact lt_of_le_of_lt (norm_sub_le _ _) (add_lt_add (hLnorm _ hzu) (hKnorm u hu))
    simpa [B, R, Metric.mem_closedBall, dist_zero_right] using hbound
  refine le_of_eq_of_le hchange ?_
  exact le_of_le_of_eq (lintegral_mono_set hsubset) rfl

/-- The planar pair kernel is integrable over a compact root set when its singularity exponent
is below the dimension. The uniform translated-kernel estimate reduces the product integral to
one finite local integral times the volume of the root set. -/
theorem complex_norm_pair_neg_rpow_lintegral_isCompact
    (K : Set ℂ) (hK : IsCompact K) (α : ℝ) (hαpos : 0 < α) (hα : α < 2) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∫⁻ p in K ×ˢ K,
        ENNReal.ofReal (‖p.1 - p.2‖ ^ (-α)) ∂volume.prod volume ≤ C := by
  obtain ⟨C, hC, huniform⟩ :=
    complex_norm_sub_neg_rpow_lintegral_uniform_compacts K K hK hK α hαpos hα
  let f : ℂ × ℂ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal ((‖p.1 - p.2‖ ^ α)⁻¹)
  have hnorm : Measurable (fun p : ℂ × ℂ => ‖p.1 - p.2‖) := by fun_prop
  have hinner (x : ℂ) (hx : x ∈ K) :
      ∫⁻ y in K, f (x, y) ∂volume ≤ C := by
    have hfun : (fun y => f (x, y)) =
        fun y => ENNReal.ofReal (‖y - x‖ ^ (-α)) := by
      funext y
      rw [Real.rpow_neg (norm_nonneg _), norm_sub_rev]
    exact hfun ▸ huniform x hx
  refine ⟨C * volume K, ENNReal.mul_ne_top hC hK.measure_ne_top, ?_⟩
  conv_lhs => arg 2; equals f =>
    funext p
    dsimp [f]
    rw [Real.rpow_neg (norm_nonneg (p.1 - p.2))]
  rw [setLIntegral_prod f (ENNReal.measurable_ofReal.comp (measurable_inv.comp ((Real.continuous_rpow_const hαpos.le).measurable.comp hnorm))).aemeasurable]
  refine le_of_le_of_eq (setLIntegral_mono measurable_const hinner) ?_
  simp

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory ProbabilityTheory Set
open scoped Distributions ENNReal NNReal Topology

/-! Mellin representation of negative powers by the Gamma integral. -/

/-- For a positive mass, its negative `q`th power is a normalized Laplace integral. -/
theorem ofReal_rpow_neg_eq_mellin_lintegral
    {m q : ℝ} (hm : 0 < m) (hq : 0 < q) :
    ENNReal.ofReal (m ^ (-q)) = ENNReal.ofReal (1 / Real.Gamma q) *
      ∫⁻ t in Ioi 0,
        ENNReal.ofReal (t ^ (q - 1) * Real.exp (-(m * t))) ∂volume := by
  let F : ℝ → ℝ := fun t => Real.exp (-t) * t ^ (q - 1)
  let G : ℝ → ℝ := fun t => t ^ (q - 1) * Real.exp (-(m * t))
  have hEq (t : ℝ) (ht : t ∈ Ioi 0) :
      F (m * t) = m ^ (q - 1) * G t := by
    simp [F, G, Real.exp_neg, Real.mul_rpow hm.le ht.le]
    ring
  have hGint : IntegrableOn G (Ioi 0) volume := by
    have hconst := (integrableOn_congr_fun hEq measurableSet_Ioi).mp ((integrableOn_Ioi_comp_mul_left_iff F 0 hm).2 (by simpa using Real.GammaIntegral_convergent hq))
    exact (integrable_smul_iff (Real.rpow_pos_of_pos hm _).ne' G).mp hconst
  have hlin := (Real.integral_rpow_mul_exp_neg_mul_Ioi hq hm).symm ▸ (ofReal_integral_eq_lintegral_ofReal hGint (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_nonneg _))).symm
  rw [hlin, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  trans (1 / m) ^ q
  · rw [Real.rpow_def_of_pos hm, one_div, Real.rpow_def_of_pos (inv_pos.mpr hm),
      Real.log_inv]
    congr 1
    ring
  field_simp

/-! Concrete Gaussian domination for the finite Laplace interpolation derivative. -/

/-- The derivative of a finite Laplace test is bounded by a finite linear combination of the
absolute standard Gaussian coordinates, uniformly on compact subintervals of `(0,1)`. -/
theorem finiteChaosMatrixLaplaceInterpolationTestDerivative_norm_le
    {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (a : Fin (n + 1) → ℝ) (γ s t ε : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hs : 0 ≤ s)
    (hε : 0 < ε) (hεt : 2 * ε ≤ t) (hεt' : 2 * ε ≤ 1 - t)
    (r : ℝ) (hr : r ∈ Metric.ball t ε)
    (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :
    ‖kahaneInterpolatedTestDerivative
        (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
        (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ
        (fun x => -s * Real.exp (-s * x)) r z‖ ≤
      ∑ i, ((|γ| / (2 * Real.sqrt ε)) *
          ((∑ k, |A i k| * |z.1 k|) + (∑ k, |B i k| * |z.2 k|)) +
        (γ ^ 2 / 2) * |finiteChaosMatrixRowVariance A i -
          finiteChaosMatrixRowVariance B i|) := by
  classical
  have hrball : |r - t| < ε := hr
  have hrlo : ε ≤ r := by
    have h := abs_lt.mp hrball
    linarith
  have hrhi : ε ≤ 1 - r := by
    have h := abs_lt.mp hrball
    linarith
  have hsqrtR : Real.sqrt ε ≤ Real.sqrt r := Real.sqrt_le_sqrt hrlo
  have hsqrtS := Real.sqrt_le_sqrt hrhi
  have hdenE : 0 < 2 * Real.sqrt ε := by positivity
  have hdenR : 0 < 2 * Real.sqrt r := by
    bound
  have hdenS : 0 < 2 * Real.sqrt (1 - r) := by
    bound
  let vA := finiteChaosMatrixRowVariance A
  let vB := finiteChaosMatrixRowVariance B
  let V := finiteChaosMatrixTwoBlockVariance A B r
  let W := finiteChaosMatrixTwoBlockField A B r
  let H : ℝ := |γ| / (2 * Real.sqrt ε)
  let score (i : Fin (n + 1)) := finiteChaosMatrixLaplaceScore A B a γ s r i z
  let deriv (i : Fin (n + 1)) :=
    γ * (finiteChaosLinearImageVector A z.1 i / (2 * Real.sqrt r) -
      finiteChaosLinearImageVector B z.2 i / (2 * Real.sqrt (1 - r))) -
      γ ^ 2 / 2 * (vA i - vB i)
  have hderiv (i : Fin (n + 1)) :
      ‖deriv i‖ ≤ H *
        ((∑ k, |A i k| * |z.1 k|) + (∑ k, |B i k| * |z.2 k|)) +
          (γ ^ 2 / 2) * |vA i - vB i| := by
    have hdivA :
        |finiteChaosLinearImageVector A z.1 i / (2 * Real.sqrt r)| ≤
          |finiteChaosLinearImageVector A z.1 i| / (2 * Real.sqrt ε) := by
      rw [abs_div, abs_of_pos hdenR]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hdenE (by linarith)
    have hdivB :
        |finiteChaosLinearImageVector B z.2 i / (2 * Real.sqrt (1 - r))| ≤
          |finiteChaosLinearImageVector B z.2 i| / (2 * Real.sqrt ε) := by
      rw [abs_div, abs_of_pos hdenS]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hdenE (by linarith)
    have htriangle : |deriv i| ≤
        |γ| * (|finiteChaosLinearImageVector A z.1 i / (2 * Real.sqrt r)| +
          |finiteChaosLinearImageVector B z.2 i / (2 * Real.sqrt (1 - r))|) +
          |γ ^ 2 / 2 * (vA i - vB i)| := by
      refine le_trans (abs_sub _ _) ?_
      simp
      gcongr
      exact abs_sub _ _
    have hfactor :=
      add_le_add hdivA hdivB
    have hvarAbs : |γ ^ 2 / 2 * (vA i - vB i)| =
        (γ ^ 2 / 2) * |vA i - vB i| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
    refine le_trans htriangle ?_
    trans |γ| * (|finiteChaosLinearImageVector A z.1 i| / (2 * Real.sqrt ε) +
      |finiteChaosLinearImageVector B z.2 i| / (2 * Real.sqrt ε)) +
      |γ ^ 2 / 2 * (vA i - vB i)|
    · gcongr
    refine le_of_eq_of_le (b := H * (|finiteChaosLinearImageVector A z.1 i| +
      |finiteChaosLinearImageVector B z.2 i|) +
      (γ ^ 2 / 2) * |vA i - vB i|) ?_ ?_
    · grind
    have hH : 0 ≤ H := by positivity
    exact add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add (by
        refine le_of_le_of_eq (Finset.abs_sum_le_sum_abs _ _) ?_
        simp) (by
        refine le_of_le_of_eq (Finset.abs_sum_le_sum_abs _ _) ?_
        simp)) hH) le_rfl
  rw [kahaneInterpolatedLaplaceTestDerivative_eq_score_sum]
  refine le_trans (norm_sum_le _ _) ?_
  apply Finset.sum_le_sum
  intro i hi
  calc
    ‖score i * deriv i‖ = ‖score i‖ * ‖deriv i‖ := norm_mul _ _
    _ ≤ 1 * ‖deriv i‖ := mul_le_mul_of_nonneg_right (by
      exact finiteChaos_laplace_first_weight_bound a
        _ γ s ha hs
        _ i) (norm_nonneg _)
    _ = ‖deriv i‖ := by simp
    _ = |deriv i| := Real.norm_eq_abs _
    _ ≤ H * ((∑ k, |A i k| * |z.1 k|) +
        (∑ k, |B i k| * |z.2 k|)) +
        (γ ^ 2 / 2) * |vA i - vB i| := hderiv i

/-- A concrete integrable majorant for the finite Laplace interpolation derivative. -/
def finiteChaosMatrixLaplaceInterpolationDerivativeBound
    {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (γ ε : ℝ) (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) : ℝ :=
  ∑ i, ((|γ| / (2 * Real.sqrt ε)) *
      ((∑ k, |A i k| * |z.1 k|) + (∑ k, |B i k| * |z.2 k|)) +
        (γ ^ 2 / 2) * |finiteChaosMatrixRowVariance A i -
          finiteChaosMatrixRowVariance B i|)

/-- The concrete majorant is integrable under the product standard-Gaussian law. -/
theorem finiteChaosMatrixLaplaceInterpolationDerivativeBound_integrable
    {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (γ ε : ℝ) :
    Integrable (finiteChaosMatrixLaplaceInterpolationDerivativeBound A B γ ε)
      ((standardGaussianFinMeasure n).prod (standardGaussianFinMeasure n)) := by
  classical
  let μ := standardGaussianFinMeasure n
  let ν := μ.prod μ
  have hcoordPi (k : Fin (n + 1)) : Integrable
      (· k) μ := by
    simpa [μ, standardGaussianFinMeasure] using
      (integrable_eval IsGaussian.integrable_id)
  have hcoordX (k : Fin (n + 1)) : Integrable
      (fun z => |z.1 k|) ν := by
    simpa only [Real.norm_eq_abs] using (hcoordPi k).norm.comp_fst μ
  have hcoordY (k : Fin (n + 1)) : Integrable
      (fun z => |z.2 k|) ν := by
    simpa only [Real.norm_eq_abs] using (hcoordPi k).norm.comp_snd μ
  have hArow (i : Fin (n + 1)) : Integrable
      (fun z =>
        ∑ k, |A i k| * |z.1 k|) ν := by
    apply integrable_finsetSum Finset.univ
    intro k hk
    simpa [mul_comm] using (hcoordX k).const_mul |A i k|
  have hBrow (i : Fin (n + 1)) : Integrable
      (fun z =>
        ∑ k, |B i k| * |z.2 k|) ν := by
    apply integrable_finsetSum Finset.univ
    intro k hk
    simpa [mul_comm] using (hcoordY k).const_mul |B i k|
  have hterm (i : Fin (n + 1)) : Integrable
      (fun z =>
        (|γ| / (2 * Real.sqrt ε)) *
            ((∑ k, |A i k| * |z.1 k|) + (∑ k, |B i k| * |z.2 k|)) +
          (γ ^ 2 / 2) * |finiteChaosMatrixRowVariance A i -
            finiteChaosMatrixRowVariance B i|) ν := by
    have hsum := (hArow i).add (hBrow i)
    have hscaled : Integrable (fun z =>
        (|γ| / (2 * Real.sqrt ε)) *
          ((∑ k, |A i k| * |z.1 k|) + (∑ k, |B i k| * |z.2 k|))) ν := by
      have heq :
          (fun z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
            ((∑ k, |A i k| * |z.1 k|) + (∑ k, |B i k| * |z.2 k|)) *
              (|γ| / (2 * Real.sqrt ε))) =
          (fun z => (|γ| / (2 * Real.sqrt ε)) *
            ((∑ k, |A i k| * |z.1 k|) + (∑ k, |B i k| * |z.2 k|))) := by
        funext z
        ring
      exact heq ▸ (hsum.const_mul (|γ| / (2 * Real.sqrt ε)))
    exact hscaled.add (integrable_const _)
  have hsum : Integrable
      (fun z =>
        ∑ i, ((|γ| / (2 * Real.sqrt ε)) *
            ((∑ k, |A i k| * |z.1 k|) + (∑ k, |B i k| * |z.2 k|)) +
          (γ ^ 2 / 2) * |finiteChaosMatrixRowVariance A i -
            finiteChaosMatrixRowVariance B i|)) ν := by
    fun_prop
  assumption

/-- The expectation derivative sign is now concrete: the only analytic input is the finite
standard-Gaussian first moment, which supplies the derivative majorant. -/
theorem finiteChaosMatrixLaplaceInterpolationExpectation_deriv_nonpos_concrete
    {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (a : Fin (n + 1) → ℝ) (γ s t : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hs : 0 ≤ s) (ht : 0 < t) (ht1 : t < 1)
    (hcov : ∀ i j, finiteChaosMatrixRowCovariance A i j ≤
      finiteChaosMatrixRowCovariance B i j) :
    HasDerivAt (finiteChaosMatrixLaplaceInterpolationExpectation A B a γ s)
      (∫ z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ),
        kahaneInterpolatedTestDerivative
          (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
          (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ
          (fun x => -s * Real.exp (-s * x)) t z
        ∂(standardGaussianFinMeasure n).prod (standardGaussianFinMeasure n)) t ∧
      (∫ z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ),
        kahaneInterpolatedTestDerivative
          (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
          (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ
          (fun x => -s * Real.exp (-s * x)) t z
        ∂(standardGaussianFinMeasure n).prod (standardGaussianFinMeasure n)) ≤ 0 := by
  classical
  let ε : ℝ := min (t / 2) ((1 - t) / 2)
  have hε : 0 < ε := by
    positivity
  have h2εt : 2 * ε ≤ t := by
    grind
  have h2εt' : 2 * ε ≤ 1 - t := by
    grind
  have hεt : ε ≤ t := by linarith
  have hεt' : ε ≤ 1 - t := by linarith
  let μ := standardGaussianFinMeasure n
  let ν := μ.prod μ
  let F : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ := fun z =>
    Real.exp (-s * kahaneInterpolatedMass
      (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
      (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ t z)
  have hFcont : Continuous F := by
    fun_prop [finiteChaosLinearImageVector, kahaneInterpolatedMass,
      finiteChaosVectorMass, finiteChaosVectorWeight]
  have hMeas : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable
      (fun z =>
        Real.exp (-s * kahaneInterpolatedMass
          (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
          (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ r z)) ν := by
    filter_upwards [] with r
    have hcont : Continuous (fun z =>
        Real.exp (-s * kahaneInterpolatedMass
          (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
          (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ r z)) := by
      fun_prop [finiteChaosLinearImageVector, kahaneInterpolatedMass,
        finiteChaosVectorMass, finiteChaosVectorWeight]
    exact hcont.aestronglyMeasurable
  have hInt : Integrable F ν := by
    have hmass (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :
        0 ≤ kahaneInterpolatedMass
          (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
          (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ t z := by
      exact finiteChaosVectorMass_nonneg a
        _ γ ha
        _
    have hbound (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :
        ‖F z‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      apply Real.exp_le_one_iff.mpr
      nlinarith [hs, hmass z]
    apply (integrable_const 1).mono'
    · exact hFcont.aestronglyMeasurable
    · filter_upwards [] with z
      exact hbound z
  have hDMeas : AEStronglyMeasurable
      (kahaneInterpolatedTestDerivative
          (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
          (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ
          (fun x => -s * Real.exp (-s * x)) t) ν := by
    have hcont : Continuous (kahaneInterpolatedTestDerivative
          (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
          (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ
          (fun x => -s * Real.exp (-s * x)) t) := by
      fun_prop [finiteChaosLinearImageVector, kahaneInterpolatedTestDerivative,
        kahaneInterpolatedMass, finiteChaosVectorMass, finiteChaosVectorWeight]
    exact hcont.aestronglyMeasurable
  let b := finiteChaosMatrixLaplaceInterpolationDerivativeBound A B γ ε
  have hb : Integrable b ν := by
    exact finiteChaosMatrixLaplaceInterpolationDerivativeBound_integrable A B γ ε
  have hbound : ∀ᵐ z ∂ν, ∀ r ∈ Metric.ball t ε,
      ‖kahaneInterpolatedTestDerivative
        (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
        (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ
        (fun x => -s * Real.exp (-s * x)) r z‖ ≤ b z := by
    filter_upwards [] with z
    intro r hr
    exact finiteChaosMatrixLaplaceInterpolationTestDerivative_norm_le
      A B a γ s t ε ha hs hε h2εt h2εt' r hr z
  /- Under the local dominated-differentiation contract, the finite Laplace expectation has a
nonpositive derivative whenever the two covariance matrices are entrywise ordered. -/
  have hresult :
      HasDerivAt (finiteChaosMatrixLaplaceInterpolationExpectation A B a γ s)
        (∫ z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ),
          kahaneInterpolatedTestDerivative
            (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
            (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ
            (fun x => -s * Real.exp (-s * x)) t z
          ∂(standardGaussianFinMeasure n).prod (standardGaussianFinMeasure n)) t ∧
        (∫ z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ),
          kahaneInterpolatedTestDerivative
            (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
            (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ
            (fun x => -s * Real.exp (-s * x)) t z
          ∂(standardGaussianFinMeasure n).prod (standardGaussianFinMeasure n)) ≤ 0 := by
    constructor
    · exact finiteChaosMatrixLaplaceInterpolationExpectation_hasDerivAt A B a γ s t ε
        hε hεt hεt' hMeas (by assumption) hDMeas b (by assumption) (by assumption)
    · exact finiteChaosMatrixLaplaceInterpolation_derivative_integral_nonpos
        A B a γ s t ha hs ht ht1 hcov
  assumption

/-! Endpoint comparison for the finite Laplace interpolation. -/

/-- The Laplace expectation at the `A` endpoint is bounded by the expectation at the `B`
endpoint, with no nonsingularity requirement on either matrix. -/
theorem finiteChaosMatrixLaplaceInterpolationExpectation_endpoint_le
    {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (a : Fin (n + 1) → ℝ) (γ s : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hs : 0 ≤ s)
    (hcov : ∀ i j, finiteChaosMatrixRowCovariance A i j ≤
      finiteChaosMatrixRowCovariance B i j) :
    finiteChaosMatrixLaplaceInterpolationExpectation A B a γ s 1 ≤
      finiteChaosMatrixLaplaceInterpolationExpectation A B a γ s 0 := by
  classical
  let f := finiteChaosMatrixLaplaceInterpolationExpectation A B a γ s
  let μ := standardGaussianFinMeasure n
  let ν := μ.prod μ
  let g : ℝ → ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) → ℝ := fun t z =>
    Real.exp (-s * kahaneInterpolatedMass
      (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
      (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ t z)
  have hgcont (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :
      Continuous (g · z) := by
    fun_prop [kahaneInterpolatedMass, finiteChaosMatrixTwoBlockField,
      finiteChaosMatrixTwoBlockVariance, finiteChaosMatrixRowVariance,
      finiteChaosMatrixRowCovariance, finiteChaosLinearImageVector,
      finiteChaosVectorMass, finiteChaosVectorWeight]
  have hgz (t : ℝ) : Continuous (g t) := by
    fun_prop [kahaneInterpolatedMass, finiteChaosMatrixTwoBlockField,
      finiteChaosMatrixTwoBlockVariance, finiteChaosMatrixRowVariance,
      finiteChaosMatrixRowCovariance, finiteChaosLinearImageVector,
      finiteChaosVectorMass, finiteChaosVectorWeight]
  have hbound (t : ℝ) (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :
      ‖g t z‖ ≤ 1 := by
    have hmass : 0 ≤ kahaneInterpolatedMass
        (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
        (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ t z :=
      finiteChaosVectorMass_nonneg a _ γ ha
        _
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_one_iff.mpr
    nlinarith [hs, hmass]
  have hconstInt : Integrable (fun _ => (1 : ℝ)) ν := by
    fun_prop
  have hDCT (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 0)) :
      Tendsto (fun k => ∫ z, g (u k) z ∂ν) atTop (𝓝 (∫ z, g 0 z ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · intro k
      fun_prop
    · exact hconstInt
    · intro k
      filter_upwards [] with z
      bound
    · filter_upwards [] with z
      exact (hgcont z).continuousAt.tendsto.comp hu
  have hDCTone (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 1)) :
      Tendsto (fun k => ∫ z, g (u k) z ∂ν) atTop (𝓝 (∫ z, g 1 z ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · intro k
      fun_prop
    · exact hconstInt
    · intro k
      filter_upwards [] with z
      bound
    · filter_upwards [] with z
      exact (hgcont z).continuousAt.tendsto.comp hu
  let u : ℕ → ℝ := fun k => 1 / (k + 1)
  have hu0 : Tendsto u atTop (𝓝 0) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hu1 : Tendsto (1 - u ·) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hu0
  have hcomparison : ∀ᶠ k : ℕ in atTop, f (1 - u k) ≤ f (u k) := by
    /- The concrete interior derivative sign makes the finite Laplace interpolation antitone. -/
    have finiteChaosMatrixLaplaceInterpolationExpectation_antitoneOn :
        AntitoneOn (finiteChaosMatrixLaplaceInterpolationExpectation A B a γ s)
          (Set.Ioo 0 1) := by
      let f := finiteChaosMatrixLaplaceInterpolationExpectation A B a γ s
      have hderiv (t : ℝ) (ht : t ∈ Set.Ioo 0 1) := finiteChaosMatrixLaplaceInterpolationExpectation_deriv_nonpos_concrete
          A B a γ s t ha hs ht.1 ht.2 hcov
      have hfdiff : DifferentiableOn ℝ f (Set.Ioo 0 1) := by
        intro t ht
        exact (hderiv t ht).1.differentiableAt.differentiableWithinAt
      have hfderiv : ∀ t ∈ Set.Ioo 0 1, deriv f t ≤ 0 := by
        intro t ht
        exact (hderiv t ht).1.deriv ▸ (hderiv t ht).2
      exact antitoneOn_of_deriv_nonpos (convex_Ioo 0 1) (by
        intro t ht
        exact (hderiv t ht).1.continuousAt.continuousWithinAt)
        (by simpa using hfdiff) (by simpa using hfderiv)
    filter_upwards [(eventually_atTop.2 ⟨1, fun _ hk => hk⟩)] with k hk
    have hkReal : (2 : ℝ) ≤ k + 1 := by exact_mod_cast by omega
    have huHalf : u k ≤ (1 / 2) := by
      apply one_div_le_one_div_of_le (by norm_num)
      simpa [u] using hkReal
    have huPos : 0 < u k := by positivity
    have huLtOne : u k < 1 := lt_of_le_of_lt huHalf (by norm_num)
    have hupperPos : 0 < 1 - u k := by linarith
    have hupperLtOne : 1 - u k < 1 := by linarith
    exact finiteChaosMatrixLaplaceInterpolationExpectation_antitoneOn ⟨huPos, huLtOne⟩ ⟨hupperPos, hupperLtOne⟩ (by linarith)
  exact le_of_tendsto_of_tendsto (by
    simpa [f, g, finiteChaosMatrixLaplaceInterpolationExpectation, ν, μ] using hDCTone
      _ hu1) (hDCT u hu0) hcomparison

/-- At the endpoints, the unused independent Gaussian block integrates out, leaving the usual
single standard-Gaussian expectation of each matrix linear image. -/
theorem finiteChaosMatrixLaplaceInterpolationExpectation_endpoint_eq
    {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (a : Fin (n + 1) → ℝ) (γ s : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hs : 0 ≤ s) :
    finiteChaosMatrixLaplaceInterpolationExpectation A B a γ s 1 =
        ∫ x : Fin (n + 1) → ℝ,
          Real.exp (-s * finiteChaosVectorMass a (finiteChaosMatrixRowVariance A) γ
            (finiteChaosLinearImageVector A x)) ∂standardGaussianFinMeasure n ∧
      finiteChaosMatrixLaplaceInterpolationExpectation A B a γ s 0 =
        ∫ x : Fin (n + 1) → ℝ,
          Real.exp (-s * finiteChaosVectorMass a (finiteChaosMatrixRowVariance B) γ
            (finiteChaosLinearImageVector B x)) ∂standardGaussianFinMeasure n := by
  classical
  let μ := standardGaussianFinMeasure n
  let ν := μ.prod μ
  let gA : (Fin (n + 1) → ℝ) → ℝ := fun x =>
    Real.exp (-s * finiteChaosVectorMass a (finiteChaosMatrixRowVariance A) γ
      (finiteChaosLinearImageVector A x))
  let gB : (Fin (n + 1) → ℝ) → ℝ := fun x =>
    Real.exp (-s * finiteChaosVectorMass a (finiteChaosMatrixRowVariance B) γ
      (finiteChaosLinearImageVector B x))
  have hgAcont : Continuous gA := by
    fun_prop [finiteChaosVectorMass, finiteChaosVectorWeight, finiteChaosLinearImageVector]
  have hgBcont : Continuous gB := by
    fun_prop [finiteChaosVectorMass, finiteChaosVectorWeight, finiteChaosLinearImageVector]
  have hboundA (x : Fin (n + 1) → ℝ) : ‖gA x‖ ≤ 1 := by
    have hmass : 0 ≤ finiteChaosVectorMass a (finiteChaosMatrixRowVariance A) γ
        (finiteChaosLinearImageVector A x) :=
      finiteChaosVectorMass_nonneg a _ γ ha _
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_one_iff.mpr
    nlinarith [hs, hmass]
  have hboundB (x : Fin (n + 1) → ℝ) : ‖gB x‖ ≤ 1 := by
    have hmass : 0 ≤ finiteChaosVectorMass a (finiteChaosMatrixRowVariance B) γ
        (finiteChaosLinearImageVector B x) :=
      finiteChaosVectorMass_nonneg a _ γ ha _
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_one_iff.mpr
    nlinarith [hs, hmass]
  have hfieldA (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :
      kahaneInterpolatedMass
        (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
        (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ 1 z =
        finiteChaosVectorMass a (finiteChaosMatrixRowVariance A) γ
          (finiteChaosLinearImageVector A z.1) := by
    simp [kahaneInterpolatedMass, finiteChaosVectorMass, finiteChaosVectorWeight,
      finiteChaosMatrixRowVariance, finiteChaosMatrixRowCovariance,
      finiteChaosLinearImageVector]
  have hfieldB (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :
      kahaneInterpolatedMass
        (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
        (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ 0 z =
        finiteChaosVectorMass a (finiteChaosMatrixRowVariance B) γ
          (finiteChaosLinearImageVector B z.2) := by
    simp [kahaneInterpolatedMass, finiteChaosVectorMass, finiteChaosVectorWeight,
      finiteChaosMatrixRowVariance, finiteChaosMatrixRowCovariance,
      finiteChaosLinearImageVector]
  constructor
  · change (∫ z, Real.exp (-s * kahaneInterpolatedMass
        (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
        (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ 1 z) ∂ν) = _
    conv_lhs => rhs; ext z; rw [hfieldA]
    rw [integral_prod _ ((Integrable.of_bound hgAcont.aestronglyMeasurable 1 (ae_of_all μ hboundA)).comp_fst μ)]
    simp [gA, μ]
  · change (∫ z, Real.exp (-s * kahaneInterpolatedMass
        (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
        (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ 0 z) ∂ν) = _
    rw [show (fun z =>
      Real.exp (-s * kahaneInterpolatedMass
        (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
        (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ 0 z)) =
      (gB ·.2) by
      funext z
      rw [hfieldB],
      integral_prod _ ((Integrable.of_bound hgBcont.aestronglyMeasurable 1 (ae_of_all μ hboundB)).comp_snd μ)]
    simp [gB, μ]

/-! Finite Gaussian Laplace comparison via square-root standard Gaussian representations. -/

/-- The finite Laplace comparison for arbitrary centered jointly Gaussian vectors. Each possibly
singular Gaussian law is represented as a square matrix image of independent standard normals. -/
theorem kahane_finite_laplace_lintegral
    {ΩX ΩY : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY] {n : ℕ}
    (PX : Measure ΩX) (PY : Measure ΩY)
    (X : ΩX → Fin (n + 1) → ℝ) (Y : ΩY → Fin (n + 1) → ℝ)
    (hX : DOZZ.IsCenteredJointlyGaussian PX X)
    (hY : DOZZ.IsCenteredJointlyGaussian PY Y)
    (a : Fin (n + 1) → ℝ) (ha : ∀ i, 0 ≤ a i) (γ s : ℝ) (hs : 0 ≤ s)
    (hcov : ∀ i j, DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω j) ≤
      DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω j)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-s * DOZZ.finiteChaosMass PX X a γ ω)) ∂PX ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-s * DOZZ.finiteChaosMass PY Y a γ ω)) ∂PY := by
  classical
  have : IsProbabilityMeasure PX := hX.1
  have : IsProbabilityMeasure PY := hY.1
  obtain ⟨A, hXlaw, hXcov⟩ := centeredJointlyGaussian_standardLinearRepresentation PX X hX
  obtain ⟨B, hYlaw, hYcov⟩ := centeredJointlyGaussian_standardLinearRepresentation PY Y hY
  let μ := standardGaussianFinMeasure n
  let TX : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := Matrix.mulVec A
  let TY : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := Matrix.mulVec B
  let FX : (Fin (n + 1) → ℝ) → ℝ := fun z =>
    Real.exp (-s * finiteChaosVectorMass a (finiteChaosMatrixRowVariance A) γ z)
  let FY : (Fin (n + 1) → ℝ) → ℝ := fun z =>
    Real.exp (-s * finiteChaosVectorMass a (finiteChaosMatrixRowVariance B) γ z)
  have hXae : AEMeasurable X PX := by
    apply AEMeasurable.of_eval
    intro i
    exact hX.2.1 i
  have hYae : AEMeasurable Y PY := by
    apply AEMeasurable.of_eval
    intro i
    exact hY.2.1 i
  have hFXcont : Continuous FX := by
    fun_prop [finiteChaosVectorMass, finiteChaosVectorWeight]
  have hFYcont : Continuous FY := by
    fun_prop [finiteChaosVectorMass, finiteChaosVectorWeight]
  have hFXbound (z : Fin (n + 1) → ℝ) : ‖FX z‖ ≤ 1 := by
    have hmass := finiteChaosVectorMass_nonneg a (finiteChaosMatrixRowVariance A) γ ha z
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_one_iff.mpr
    nlinarith [hs, hmass]
  have hFYbound (z : Fin (n + 1) → ℝ) : ‖FY z‖ ≤ 1 := by
    have hmass := finiteChaosVectorMass_nonneg a (finiteChaosMatrixRowVariance B) γ ha z
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_one_iff.mpr
    nlinarith [hs, hmass]
  have hFXsrc : Integrable (fun ω => FX (X ω)) PX :=
    Integrable.of_bound
      (hFXcont.aestronglyMeasurable.comp_aemeasurable hXae) 1
      (ae_of_all PX fun ω => hFXbound (X ω))
  have hFYsrc : Integrable (fun ω => FY (Y ω)) PY :=
    Integrable.of_bound
      (hFYcont.aestronglyMeasurable.comp_aemeasurable hYae) 1
      (ae_of_all PY fun ω => hFYbound (Y ω))
  have hFXmap : Integrable FX (PX.map X) :=
    (integrable_map_measure hFXcont.aestronglyMeasurable hXae).mpr hFXsrc
  have hFYmap : Integrable FY (PY.map Y) :=
    (integrable_map_measure hFYcont.aestronglyMeasurable hYae).mpr hFYsrc
  have hVarX (i : Fin (n + 1)) :
      DOZZ.gaussianVariance PX (fun ω => X ω i) = finiteChaosMatrixRowVariance A i := by
    exact hXcov i i
  have hVarY (i : Fin (n + 1)) :
      DOZZ.gaussianVariance PY (fun ω => Y ω i) = finiteChaosMatrixRowVariance B i := by
    exact hYcov i i
  have hmassX (ω : ΩX) : DOZZ.finiteChaosMass PX X a γ ω =
      finiteChaosVectorMass a (finiteChaosMatrixRowVariance A) γ (X ω) := by
    simp [DOZZ.finiteChaosMass, finiteChaosVectorMass, finiteChaosVectorWeight, hVarX]
  have hmassY (ω : ΩY) : DOZZ.finiteChaosMass PY Y a γ ω =
      finiteChaosVectorMass a (finiteChaosMatrixRowVariance B) γ (Y ω) := by
    simp [DOZZ.finiteChaosMass, finiteChaosVectorMass, finiteChaosVectorWeight, hVarY]
  have hMatrixCov (i j : Fin (n + 1)) :
      finiteChaosMatrixRowCovariance A i j ≤ finiteChaosMatrixRowCovariance B i j := by
    unfold finiteChaosMatrixRowCovariance
    rw [← hXcov, ← hYcov i j]
    exact hcov i j
  have hmatrix := finiteChaosMatrixLaplaceInterpolationExpectation_endpoint_le
    A B a γ s ha hs hMatrixCov
  have hEndpoints := finiteChaosMatrixLaplaceInterpolationExpectation_endpoint_eq
    A B a γ s ha hs
  have hreal :
      ∫ ω, Real.exp (-s * DOZZ.finiteChaosMass PX X a γ ω) ∂PX ≤
        ∫ ω, Real.exp (-s * DOZZ.finiteChaosMass PY Y a γ ω) ∂PY := by
    conv_lhs => equals ∫ x, FX (TX x) ∂μ =>
      refine Eq.trans ?_ (integral_map (by fun_prop)
        hFXcont.aestronglyMeasurable)
      rw [← show PX.map X = μ.map TX by
        assumption]
      refine Eq.trans ?_ (integral_map hXae hFXmap.aestronglyMeasurable).symm
      apply integral_congr_ae
      exact ae_of_all PX fun ω => by simp [FX, hmassX]
    conv_rhs => equals ∫ x, FY (TY x) ∂μ =>
      refine Eq.trans ?_ (integral_map (by fun_prop)
        hFYcont.aestronglyMeasurable)
      rw [← show PY.map Y = μ.map TY by
        assumption]
      refine Eq.trans ?_ (integral_map hYae hFYmap.aestronglyMeasurable).symm
      apply integral_congr_ae
      exact ae_of_all PY fun ω => by simp [FY, hmassY]
    have hmatrix' := hmatrix
    rw [hEndpoints.1, hEndpoints.2] at hmatrix'
    exact hmatrix'
  have hExpIntY : Integrable
      (fun ω => Real.exp (-s * DOZZ.finiteChaosMass PY Y a γ ω)) PY := by
    conv_lhs => equals fun ω => FY (Y ω) => simp [FY, hmassY]
    exact hFYsrc
  have hnonnegX : 0 ≤ᵐ[PX]
      (fun ω => Real.exp (-s * DOZZ.finiteChaosMass PX X a γ ω)) :=
    ae_of_all PX fun ω => Real.exp_nonneg _
  have hnonnegY : 0 ≤ᵐ[PY]
      (fun ω => Real.exp (-s * DOZZ.finiteChaosMass PY Y a γ ω)) :=
    ae_of_all PY fun ω => Real.exp_nonneg _
  rw [← ofReal_integral_eq_lintegral_ofReal (by
    conv_lhs => equals fun ω => FX (X ω) => simp [FX, hmassX]
    exact hFXsrc) hnonnegX,
    ← ofReal_integral_eq_lintegral_ofReal hExpIntY hnonnegY]
  gcongr

/-! Finite Laplace Kahane comparison for arbitrary finite index types. -/

/-- Reindexing a finite family preserves centered joint Gaussianity. -/
theorem centeredJointlyGaussian_reindex
    {Ω κ ι : Type*} [MeasurableSpace Ω] [Fintype κ] [Fintype ι]
    (P : Measure Ω) (e : κ ≃ ι) (Z : Ω → ι → ℝ)
    (hZ : DOZZ.IsCenteredJointlyGaussian P Z) :
    DOZZ.IsCenteredJointlyGaussian P (fun ω k => Z ω (e k)) := by
  refine ⟨hZ.1, ?_, ?_⟩
  · intro k
    exact hZ.2.1 (e k)
  · intro a
    let b : ι → ℝ := fun i => a (e.symm i)
    have hsum (ω : Ω) :
        (∑ k, a k * Z ω (e k)) = ∑ i, b i * Z ω i := by
      refine Eq.trans (e.symm.sum_comp (fun k => a k * Z ω (e k))).symm ?_
      simp [b]
    have hsumFun := funext hsum
    obtain ⟨v, hmap⟩ := (hZ.2.2 b).2
    refine ⟨hsumFun ▸ (hZ.2.2 b).1, v, ?_⟩
    exact hsumFun ▸ hmap

/-- The finite Laplace Kahane comparison for arbitrary finite families of coordinates. Empty
families have zero chaos mass; nonempty families are reindexed by `Fin (card ι)`. -/
theorem kahane_finite_laplace_lintegral_fintype
    {ΩX ΩY ι : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY] [Fintype ι]
    (PX : Measure ΩX) (PY : Measure ΩY)
    (X : ΩX → ι → ℝ) (Y : ΩY → ι → ℝ)
    (hX : DOZZ.IsCenteredJointlyGaussian PX X) (hY : DOZZ.IsCenteredJointlyGaussian PY Y)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (γ s : ℝ) (hs : 0 ≤ s)
    (hcov : ∀ i j, DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω j) ≤
      DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω j)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-s * DOZZ.finiteChaosMass PX X a γ ω)) ∂PX ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-s * DOZZ.finiteChaosMass PY Y a γ ω)) ∂PY := by
  classical
  by_cases hι : Nonempty ι
  · have hcardNe : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
    let n := Fintype.card ι - 1
    have hcard : Fintype.card ι = n + 1 := by
      omega
    let e := (Fintype.equivFinOfCardEq hcard).symm
    let X' : ΩX → Fin (n + 1) → ℝ := fun ω i => X ω (e i)
    let Y' : ΩY → Fin (n + 1) → ℝ := fun ω i => Y ω (e i)
    let a' : Fin (n + 1) → ℝ := fun i => a (e i)
    have hmassX (ω : ΩX) : DOZZ.finiteChaosMass PX X' a' γ ω =
        DOZZ.finiteChaosMass PX X a γ ω := by
      exact e.sum_comp (fun i => a i * Real.exp
        (γ * X ω i - γ ^ 2 / 2 * DOZZ.gaussianVariance PX (X · i)))
    have hmassY (ω : ΩY) : DOZZ.finiteChaosMass PY Y' a' γ ω =
        DOZZ.finiteChaosMass PY Y a γ ω := by
      exact e.sum_comp (fun i => a i * Real.exp
        (γ * Y ω i - γ ^ 2 / 2 * DOZZ.gaussianVariance PY (Y · i)))
    have hfin := kahane_finite_laplace_lintegral PX PY X' Y' (centeredJointlyGaussian_reindex PX e X hX) (centeredJointlyGaussian_reindex PY e Y hY) a' (fun i => ha (e i)) γ s hs (by
      intro i j
      exact hcov _ _)
    conv_lhs => equals (∫⁻ ω, ENNReal.ofReal
      (Real.exp (-s * DOZZ.finiteChaosMass PX X' a' γ ω)) ∂PX) =>
      symm
      apply lintegral_congr_ae
      exact ae_of_all PX fun ω => by simp [hmassX]
    conv_rhs => equals (∫⁻ ω, ENNReal.ofReal
      (Real.exp (-s * DOZZ.finiteChaosMass PY Y' a' γ ω)) ∂PY) =>
      symm
      apply lintegral_congr_ae
      exact ae_of_all PY fun ω => by simp [hmassY]
    exact hfin
  · have hmassX (ω : ΩX) : DOZZ.finiteChaosMass PX X a γ ω = 0 := by
      have huniv : (Finset.univ : Finset ι) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr (fun i _ => hι ⟨i⟩)
      simp [DOZZ.finiteChaosMass, huniv]
    have hmassY (ω : ΩY) : DOZZ.finiteChaosMass PY Y a γ ω = 0 := by
      simp [DOZZ.finiteChaosMass, Finset.eq_empty_iff_forall_notMem.mpr (fun i _ => hι ⟨i⟩)]
    simp only [hmassX, hmassY, mul_zero, Real.exp_zero, ENNReal.ofReal_one,
      lintegral_const, hX.1.measure_univ, hY.1.measure_univ, one_mul]
    exact le_rfl

/-! Negative finite-chaos powers from the finite Laplace comparison. -/

/-- Integrating the pointwise Mellin formula expresses a negative moment as a weighted integral
of Laplace transforms. Tonelli is applied on the probability space times the positive half-line. -/
theorem finite_rpow_neg_lintegral_eq_weighted_laplace
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : Ω → ℝ)
    (hm : ∀ ω, 0 < m ω) (hmA : AEMeasurable m P) (q : ℝ) (hq : 0 < q) :
    ∫⁻ ω, ENNReal.rpow (ENNReal.ofReal (m ω)) (-q) ∂P =
      ENNReal.ofReal (1 / Real.Gamma q) *
        ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (q - 1)) *
          (∫⁻ ω, ENNReal.ofReal (Real.exp (-(m ω * t))) ∂P) ∂volume := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  let c := ENNReal.ofReal (1 / Real.Gamma q)
  let f : Ω → ℝ → ℝ≥0∞ := fun ω t =>
    ENNReal.ofReal (t ^ (q - 1) * Real.exp (-(m ω * t)))
  have hf : AEMeasurable (Function.uncurry f) (P.prod ν) := by
    have hmprod : AEMeasurable (fun z : Ω × ℝ => m z.1) (P.prod ν) := hmA.comp_fst
    have hexp := Real.measurable_exp.comp_aemeasurable (hmprod.mul measurable_snd.aemeasurable).neg
    have hpow : Measurable (fun z : Ω × ℝ => z.2 ^ (q - 1)) := by fun_prop
    exact (hpow.aemeasurable.mul hexp).ennreal_ofReal
  have hpoint (ω : Ω) :
      ENNReal.rpow (ENNReal.ofReal (m ω)) (-q) =
        c * ∫⁻ t in Ioi (0 : ℝ), f ω t ∂volume := by
    change ENNReal.ofReal (m ω) ^ (-q) = _
    rw [ENNReal.ofReal_rpow_of_pos (hm ω)]
    simpa [c, f] using ofReal_rpow_neg_eq_mellin_lintegral (hm ω) hq
  trans c * ∫⁻ ω, ∫⁻ t, f ω t ∂ν ∂P
  · rw [← lintegral_const_mul' c _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    exact ae_of_all P hpoint
  trans c * ∫⁻ t, ∫⁻ ω, f ω t ∂P ∂ν
  · congr 1
    exact lintegral_lintegral_swap hf
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  conv_lhs => rhs; equals fun ω => ENNReal.ofReal (t ^ (q - 1)) *
    ENNReal.ofReal (Real.exp (-(m ω * t))) =>
    funext ω
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-! Coarse-scale barrier tails for admissible logarithmic Gaussian regularizations. -/

/-! Compact Riesz-kernel integrability for the reference measure of an admissible chart. -/

/-- A planar Riesz kernel with exponent below two is integrable against the product of the
reference measure restricted to a compact chart piece. The continuous reference density is bounded
on that compact set, so the product reference measure is dominated by a constant multiple of
restricted planar volume. -/
theorem admissible_logRegularization_reference_pair_kernel_lintegrable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U)
    (κ : ℝ) (hκ : 0 < κ) (hκ2 : κ < 2) :
    ∫⁻ p : ℂ × ℂ,
      ENNReal.ofReal (‖p.1 - p.2‖ ^ (-κ)) ∂
        ((logRegularizationReference U dens).restrict K).prod
          ((logRegularizationReference U dens).restrict K) ≠ ∞ := by
  let ν := (logRegularizationReference U dens).restrict K
  let volK := volume.restrict K
  let c : ℝ≥0∞ := ENNReal.ofReal
      (max ((hK.bddAbove_image (hY.densityContinuous.mono hKU)).choose) 0)
  have hν : ν = volK.withDensity (fun x => ENNReal.ofReal (dens x)) := by
    simp [ν, volK, logRegularizationReference, restrict_withDensity hK.measurableSet,
      Measure.restrict_restrict_of_subset hKU]
  have hdenBound : ∀ x ∈ K, ENNReal.ofReal (dens x) ≤ c := by
    intro x hx
    dsimp [c]
    have hbdd := (hK.bddAbove_image (hY.densityContinuous.mono hKU)).choose_spec
    exact ENNReal.ofReal_le_ofReal (le_trans (hbdd (Set.mem_image_of_mem dens hx)) (le_max_left _ _))
  have hνle : ν ≤ c • volK := by
    rw [hν, ← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hdenBound x hx
  have hprod : ν.prod ν ≤ (c * c) • volK.prod volK := by
    refine le_of_le_of_eq (@Measure.prod_mono ℂ ℂ _ _ ν (c • volK) ν (c • volK)
      ?_ (by infer_instance) hνle hνle) ?_
    · rw [hν]
      infer_instance
    simp [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  obtain ⟨B, hB, hpair⟩ :=
    complex_norm_pair_neg_rpow_lintegral_isCompact K hK κ hκ hκ2
  have hcctop : c * c ≠ ∞ := by
    finiteness
  have hlin' :
      ∫⁻ p : ℂ × ℂ,
        ENNReal.ofReal (‖p.1 - p.2‖ ^ (-κ)) ∂((c * c) • volK.prod volK) =
      c * c * ∫⁻ p : ℂ × ℂ,
        ENNReal.ofReal (‖p.1 - p.2‖ ^ (-κ)) ∂volK.prod volK := by
    simp
  have hbaseLeB := hpair
  conv at hbaseLeB => lhs; lhs; equals volK.prod volK =>
    symm
    exact Measure.prod_restrict K K
  have hscaled : c * c *
      (∫⁻ p : ℂ × ℂ,
        ENNReal.ofReal (‖p.1 - p.2‖ ^ (-κ)) ∂volK.prod volK) ≤ c * c * B := by
    gcongr
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hcctop hB)
  exact (lintegral_mono' hprod (fun _ => le_rfl)).trans (hlin'.le.trans hscaled)

/-! Local finiteness of the reference measure of an admissible logarithmic regularization. -/

/-- The deterministic reference measure of an admissible logarithmic regularization is finite on
every compact subset of its chart. -/
theorem admissible_logRegularization_reference_measure_ne_top
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U) :
    logRegularizationReference U dens K ≠ ∞ := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image (hY.densityContinuous.mono hKU)
  let B₀ := max B 0
  have hpoint : ∀ x ∈ K, ENNReal.ofReal (dens x) ≤ ENNReal.ofReal B₀ := by
    intro x hx
    exact ENNReal.ofReal_le_ofReal (le_trans (hB (Set.mem_image_of_mem dens hx)) (le_max_left _ _))
  have hKmeas := hK.isClosed.measurableSet
  rw [logRegularizationReference, withDensity_apply _ hKmeas]
  apply ne_of_lt
  calc
    _ ≤
        ∫⁻ x in K, ENNReal.ofReal B₀ ∂volume.restrict U := setLIntegral_mono'
           
           
            hKmeas
            hpoint
    _ = ENNReal.ofReal B₀ * (volume.restrict U) K := by
          simp
    _ ≤ ENNReal.ofReal B₀ * volume K := by
          gcongr
          exact Measure.restrict_le_self
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

/-! Robust subcritical barrier parameters for the admissible mixed-root estimate. -/

/-- A subcritical charge admits a barrier exponent with room for the covariance-error parameter
in the two-root Gaussian tail estimate. -/
theorem exists_fixed_charge_robust_barrier_parameters
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∃ a κ η : ℝ, γ < a ∧ a < 2 * γ ∧ 0 < κ ∧ κ < 2 ∧
      0 < η ∧ η < 1 ∧
      γ ^ 2 - ((1 - η) ^ 2 * (2 * γ - a) ^ 2 / (2 * (1 + η))) ≤ κ := by
  obtain ⟨a, κ₀, hγa, ha2, hκeq, hκ₀pos, hκ₀lt⟩ :=
    exists_fixed_charge_barrier_parameters γ hγ hγ2
  let κ : ℝ := (κ₀ + 2) / 2
  have hκ₀κ : κ₀ < κ := by dsimp [κ]; linarith
  have hκpos : 0 < κ := by linarith
  have hκlt : κ < 2 := by dsimp [κ]; linarith
  let b : ℝ := 2 * γ - a
  have hb : 0 < b := by linarith
  let gap : ℝ := κ - κ₀
  have hgap : 0 < gap := by linarith
  let η : ℝ := min (1 / 2) (gap / (3 * b ^ 2))
  have hηpos : 0 < η := by
    exact lt_min (by norm_num) (div_pos hgap (by positivity))
  have hηhalf : η ≤ 1 / 2 := min_le_left _ _
  have hηgap : η ≤ gap / (3 * b ^ 2) := min_le_right _ _
  have hηlt : η < 1 := lt_of_le_of_lt hηhalf (by norm_num)
  have hfrac : (3 * η - η ^ 2) / (2 * (1 + η)) ≤ 3 * η / 2 := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * (1 + η))]
    nlinarith [sq_nonneg η]
  have hηerr : η * (3 * b ^ 2 / 2) ≤ gap / 2 := by
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_right hηgap (by positivity)) ?_
    field_simp
  refine ⟨a, κ, η, hγa, ha2, hκpos, hκlt, hηpos, hηlt, ?_⟩
  conv_lhs => arg 2; arg 1; arg 2; equals b ^ 2 => rfl
  conv_lhs => equals κ₀ + b ^ 2 * ((3 * η - η ^ 2) / (2 * (1 + η))) =>
    have hden : 1 + η ≠ 0 := ne_of_gt (by positivity)
    rw [hκeq]
    dsimp [b]
    field_simp
    ring
  trans κ₀ + b ^ 2 * (3 * η / 2)
  · gcongr
  refine le_of_eq_of_le (b := κ₀ + η * (3 * b ^ 2 / 2)) ?_ ?_
  · ring
  trans κ₀ + gap / 2
  · gcongr
  linarith

/-- Beyond one natural scale, all linear error conditions for a fixed two-root barrier hold and
the coarse radius is below the admissible cutoff. -/
theorem exists_natural_scale_after_covariance_errors
    (C γ η b cutoff : ℝ) (hC : 0 ≤ C) (hγ : 0 < γ) (hη : 0 < η)
    (hb : 0 < b) (hcutoff : 0 < cutoff) :
    ∃ k₀ : ℕ, Real.exp (-k₀) ≤ cutoff ∧
      C < k₀ ∧ C ≤ η * k₀ ∧
        2 * γ * C + 1 ≤ η * b * k₀ := by
  let T₂ := max (C + 1) (C / η + 1)
  let T₃ := max ((2 * γ * C + 1) / (η * b) + 1) (max 0 (Real.log (1 / cutoff)))
  let T := max T₂ T₃
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt T
  have hT₂ : T₂ ≤ T := le_max_left _ _
  have hT₃ : T₃ ≤ T := le_max_right _ _
  have hCplus := le_trans (le_max_left _ _) hT₂
  have hCrate := le_trans (le_max_right _ _) hT₂
  have hoffset :=
    le_trans (le_max_left _ _) hT₃
  have hlog :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT₃)
  have hTnonneg : 0 ≤ T := by
    positivity
  have hkreal := hk₀
  have hkC : C < k₀ := by linarith
  have hkCrate : C / η < k₀ := by linarith
  have hkoffset : (2 * γ * C + 1) / (η * b) < k₀ := by linarith
  refine ⟨k₀, ?_, hkC, ?_, ?_⟩
  · by_cases hcutoff1 : cutoff < 1
    · have hdiv : 1 < 1 / cutoff := by
        rw [one_lt_div₀ hcutoff]
        exact hcutoff1
      exact le_of_lt <| calc
        Real.exp (-k₀) < Real.exp (-Real.log (1 / cutoff)) :=
          Real.exp_lt_exp.mpr (by linarith)
        _ = cutoff := by
          rw [Real.exp_neg, Real.exp_log (by positivity : 0 < (1 / cutoff : ℝ))]
          field_simp
    · exact (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (Nat.cast_nonneg k₀))).trans (le_of_not_gt hcutoff1)
  · have hmul := mul_lt_mul_of_pos_left hkCrate hη
    have hcancel : η * (C / η) = C := by field_simp
    linarith
  · have hmul := mul_lt_mul_of_pos_left hkoffset (mul_pos hη hb)
    have hcancel : (η * b) * ((2 * γ * C + 1) / (η * b)) = 2 * γ * C + 1 := by
      field_simp
    apply le_of_lt
    linarith

end DOZZ.Proofs
