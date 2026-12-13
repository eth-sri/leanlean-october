/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.FiniteChaosLaplaceInterpolation

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace DOZZ.Proofs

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
        ∂((standardGaussianFinMeasure n).prod (standardGaussianFinMeasure n))) t ∧
      (∫ z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ),
        kahaneInterpolatedTestDerivative
          (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
          (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ
          (fun x => -s * Real.exp (-s * x)) t z
        ∂((standardGaussianFinMeasure n).prod (standardGaussianFinMeasure n))) ≤ 0 := by
  classical
  let ε : ℝ := min (t / 2) ((1 - t) / 2)
  have hε : 0 < ε := by positivity
  have h2εt : 2 * ε ≤ t := (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq (by ring)
  have h2εt' : 2 * ε ≤ 1 - t := (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq (by ring)
  let μ := standardGaussianFinMeasure n; let ν := μ.prod μ
  let vA := finiteChaosMatrixRowVariance A; let vB := finiteChaosMatrixRowVariance B
  let H := |γ| / (2 * Real.sqrt ε)
  let b : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ := fun z =>
    ∑ i, (H * ((∑ k, |A i k| * |z.1 k|) + (∑ k, |B i k| * |z.2 k|)) + (γ ^ 2 / 2) * |vA i - vB i|)
  have hInt : Integrable (fun z => Real.exp (-s * kahaneInterpolatedMass (finiteChaosLinearImageVector A)
      (finiteChaosLinearImageVector B) vA vB a γ t z)) ν :=
    (integrable_const (1 : ℝ)).mono'
      (by fun_prop [finiteChaosLinearImageVector, kahaneInterpolatedMass, finiteChaosVectorMass, finiteChaosVectorWeight] :
        Continuous _).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
        have hm : 0 ≤ kahaneInterpolatedMass (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B) vA vB a γ t z :=
          finiteChaosVectorMass_nonneg a (finiteChaosMatrixTwoBlockVariance A B t) γ ha (finiteChaosMatrixTwoBlockField A B t z.1 z.2)
        nlinarith [hs, hm])
  have hb : Integrable b ν := by
    have hpi (k : Fin (n + 1)) : Integrable (fun x : Fin (n + 1) → ℝ => x k) μ := by
      simpa [μ, standardGaussianFinMeasure] using (integrable_eval IsGaussian.integrable_id :
        Integrable (fun x : Fin (n + 1) → ℝ => x k) (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1))
    have hX (k : Fin (n + 1)) : Integrable (fun z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) => |z.1 k|) ν := by
      simpa only [Real.norm_eq_abs] using (hpi k).norm.comp_fst μ
    have hY (k : Fin (n + 1)) : Integrable (fun z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) => |z.2 k|) ν := by
      simpa only [Real.norm_eq_abs] using (hpi k).norm.comp_snd μ
    exact integrable_finsetSum Finset.univ fun i _ =>
      (((integrable_finsetSum Finset.univ fun k _ => (hX k).const_mul |A i k|).add
        (integrable_finsetSum Finset.univ fun k _ => (hY k).const_mul |B i k|)).const_mul H).add (integrable_const _)
  have hbound : ∀ᵐ z ∂ν, ∀ r ∈ Metric.ball t ε,
      ‖kahaneInterpolatedTestDerivative (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
        vA vB a γ (fun x => -s * Real.exp (-s * x)) r z‖ ≤ b z :=
    ae_of_all _ fun z r hr => by
      have hrb := abs_lt.mp (by simpa [Real.dist_eq] using hr : |r - t| < ε)
      have hsqR : Real.sqrt ε ≤ Real.sqrt r := Real.sqrt_le_sqrt (by linarith)
      have hsqS : Real.sqrt ε ≤ Real.sqrt (1 - r) := Real.sqrt_le_sqrt (by linarith)
      have hdenE : 0 < 2 * Real.sqrt ε := by positivity
      have hdenR : 0 < 2 * Real.sqrt r := mul_pos (by norm_num) ((Real.sqrt_pos.2 hε).trans_le hsqR)
      have hdenS : 0 < 2 * Real.sqrt (1 - r) := mul_pos (by norm_num) ((Real.sqrt_pos.2 hε).trans_le hsqS)
      rw [kahaneInterpolatedLaplaceTestDerivative_eq_score_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right (finiteChaos_laplace_first_weight_bound a (finiteChaosMatrixTwoBlockVariance A B r) γ s ha hs _ i) (norm_nonneg _)).trans ?_
      rw [one_mul, Real.norm_eq_abs]
      have hArow : |finiteChaosLinearImageVector A z.1 i| ≤ ∑ k, |A i k| * |z.1 k| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul])
      have hBrow : |finiteChaosLinearImageVector B z.2 i| ≤ ∑ k, |B i k| * |z.2 k| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul])
      have hdivA : |finiteChaosLinearImageVector A z.1 i / (2 * Real.sqrt r)| ≤ |finiteChaosLinearImageVector A z.1 i| / (2 * Real.sqrt ε) := by
        rw [abs_div, abs_of_pos hdenR]; exact div_le_div_of_nonneg_left (abs_nonneg _) hdenE (by nlinarith)
      have hdivB : |finiteChaosLinearImageVector B z.2 i / (2 * Real.sqrt (1 - r))| ≤ |finiteChaosLinearImageVector B z.2 i| / (2 * Real.sqrt ε) := by
        rw [abs_div, abs_of_pos hdenS]; exact div_le_div_of_nonneg_left (abs_nonneg _) hdenE (by nlinarith)
      calc |γ * (finiteChaosLinearImageVector A z.1 i / (2 * Real.sqrt r) - finiteChaosLinearImageVector B z.2 i / (2 * Real.sqrt (1 - r))) -
              γ ^ 2 / 2 * (vA i - vB i)|
          ≤ |γ| * (|finiteChaosLinearImageVector A z.1 i / (2 * Real.sqrt r)| + |finiteChaosLinearImageVector B z.2 i / (2 * Real.sqrt (1 - r))|) +
              (γ ^ 2 / 2) * |vA i - vB i| := by
            refine (abs_sub _ _).trans (add_le_add ?_ (by rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ γ ^ 2 / 2)]))
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
        _ ≤ |γ| * (|finiteChaosLinearImageVector A z.1 i| / (2 * Real.sqrt ε) + |finiteChaosLinearImageVector B z.2 i| / (2 * Real.sqrt ε)) +
              (γ ^ 2 / 2) * |vA i - vB i| := by gcongr
        _ = H * (|finiteChaosLinearImageVector A z.1 i| + |finiteChaosLinearImageVector B z.2 i|) + (γ ^ 2 / 2) * |vA i - vB i| := by dsimp [H]; ring
        _ ≤ H * ((∑ k, |A i k| * |z.1 k|) + (∑ k, |B i k| * |z.2 k|)) + (γ ^ 2 / 2) * |vA i - vB i| :=
            add_le_add (mul_le_mul_of_nonneg_left (add_le_add hArow hBrow) (by positivity)) le_rfl
  exact finiteChaosMatrixLaplaceInterpolationExpectation_deriv_nonpos A B a γ s t ε ha hs ht ht1 hcov hε (by linarith) (by linarith)
    (Eventually.of_forall fun r => (by fun_prop [finiteChaosLinearImageVector, kahaneInterpolatedMass, finiteChaosVectorMass, finiteChaosVectorWeight] : Continuous _).aestronglyMeasurable)
    hInt
    (by fun_prop [finiteChaosLinearImageVector, kahaneInterpolatedTestDerivative, kahaneInterpolatedMass, finiteChaosVectorMass, finiteChaosVectorWeight] : Continuous _).aestronglyMeasurable
    b hb hbound

end DOZZ.Proofs
