/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.FiniteChaosSmoothKahaneComparison
public import DOZZ.GMC.FiniteChaosTestGrowth
public import DOZZ.GMC.FiniteGaussianExponentialIntegrability

/-! Gaussian-growth integrability for the smooth Kahane interpolation derivative. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Distributions Topology

namespace DOZZ.Proofs

set_option linter.style.haveILetI false in
/-- Dominated differentiation and the Gaussian-IBP calculation together show that a smooth
convex test has nonpositive derivative along an interior finite Kahane interpolation time. -/
theorem kahaneSmoothInterpolationExpectation_hasDerivAt_nonpos
    {ΩX ΩY ι : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]
    [Fintype ι] [DecidableEq ι]
    (PX : Measure ΩX) (PY : Measure ΩY)
    (X : ΩX → ι → ℝ) (Y : ΩY → ι → ℝ)
    (hX : IsCenteredJointlyGaussian PX X) (hY : IsCenteredJointlyGaussian PY Y)
    (a vX vY : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (γ t ε : ℝ)
    (F F' F'' : ℝ → ℝ) (B₁ B₂ : ℝ)
    (hF : ∀ x, HasDerivAt F (F' x) x)
    (hF' : ∀ x, HasDerivAt F' (F'' x) x)
    (hF'meas : Measurable F') (hF''meas : Measurable F'')
    (hF'bound : ∀ x, ‖F' x‖ ≤ B₁)
    (hF''bound : ∀ x, ‖F'' x‖ ≤ B₂)
    (hF''nonneg : ∀ x, 0 ≤ x → 0 ≤ F'' x)
    (hε : 0 < ε) (hεleft : ε ≤ t) (hεright : ε ≤ 1 - t)
    (hMeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable
      (fun ω : ΩX × ΩY => F (kahaneInterpolatedMass X Y vX vY a γ s ω)) (PX.prod PY))
    (hInt : Integrable
      (fun ω : ΩX × ΩY => F (kahaneInterpolatedMass X Y vX vY a γ t ω)) (PX.prod PY))
    (hDMeas : AEStronglyMeasurable
      (fun ω : ΩX × ΩY => kahaneInterpolatedTestDerivative X Y vX vY a γ F' t ω)
      (PX.prod PY))
    (b : ΩX × ΩY → ℝ) (hb : Integrable b (PX.prod PY))
    (hbound : ∀ᵐ ω ∂(PX.prod PY), ∀ s ∈ Metric.ball t ε,
      ‖kahaneInterpolatedTestDerivative X Y vX vY a γ F' s ω‖ ≤ b ω)
    (hvX : ∀ i, vX i = DOZZ.gaussianCovariance PX
      (fun ω => X ω i) (fun ω => X ω i))
    (hvY : ∀ i, vY i = DOZZ.gaussianCovariance PY
      (fun ω => Y ω i) (fun ω => Y ω i))
    (hcov : ∀ i j, DOZZ.gaussianCovariance PX
      (fun ω => X ω i) (fun ω => X ω j) ≤ DOZZ.gaussianCovariance PY
      (fun ω => Y ω i) (fun ω => Y ω j)) :
    HasDerivAt
      (fun s => ∫ ω : ΩX × ΩY,
        F (kahaneInterpolatedMass X Y vX vY a γ s ω) ∂(PX.prod PY))
      (∫ ω : ΩX × ΩY,
        kahaneInterpolatedTestDerivative X Y vX vY a γ F' t ω ∂(PX.prod PY)) t ∧
    (∫ ω : ΩX × ΩY,
      kahaneInterpolatedTestDerivative X Y vX vY a γ F' t ω ∂(PX.prod PY)) ≤ 0 := by
  classical
  refine ⟨kahaneInterpolatedExpectation_hasDerivAt PX PY X Y vX vY a γ t ε F F' hF
    hε hεleft hεright hMeas hInt hDMeas b hb hbound, ?_⟩
  have ht : 0 < t := hε.trans_le hεleft
  have ht1 : t < 1 := by linarith [hε.trans_le hεright]
  have hB₁ : 0 ≤ B₁ := (norm_nonneg (F' 0)).trans (hF'bound 0)
  have hB₂ : 0 ≤ B₂ := (norm_nonneg (F'' 0)).trans (hF''bound 0)
  have hsqrtT : Real.sqrt t ≤ 1 := by nlinarith [Real.sq_sqrt ht.le, sq_nonneg (Real.sqrt t - 1)]
  have hsqrtOne : Real.sqrt (1 - t) ≤ 1 := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 - t), sq_nonneg (Real.sqrt (1 - t) - 1)]
  letI : IsProbabilityMeasure PX := hX.1
  letI : IsProbabilityMeasure PY := hY.1
  let μ : Measure (ΩX × ΩY) := PX.prod PY
  let v : ι → ℝ := fun i => t * vX i + (1 - t) * vY i
  let Z : ΩX × ΩY → Sum ι ι → ℝ := fun ω k => match k with | Sum.inl i => X ω.1 i | Sum.inr i => Y ω.2 i
  have hZ : IsCenteredJointlyGaussian μ Z := independent_product_concat_isCenteredJointlyGaussian PX PY X Y hX hY
  let c : Sum ι ι → ℝ := fun _ => 2 * |γ|
  have hEnv : Integrable (fun ω => Real.exp (∑ k, c k * |Z ω k|)) μ :=
    centeredJointlyGaussian_abs_linear_exp_integrable μ Z hZ c
  obtain ⟨M, hM, hscoreBound⟩ := finiteChaosVectorTestScore_exp_growth_bounds a v γ B₁ B₂ hB₁ hB₂ F' F'' hF'bound hF''bound
  obtain ⟨W, hW, hWeightBound⟩ := finiteChaosVectorWeight_absExp_bound a v γ
  have hsum_le (z : Sum ι ι → ℝ) : 2 * (|γ| * ∑ i, |kahaneSumVectorField t z i|) ≤ ∑ k, c k * |z k| := by
    have hfield : ∑ i, |kahaneSumVectorField t z i| ≤ ∑ k, |z k| := by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact add_le_add ((mul_le_mul_of_nonneg_right hsqrtT (abs_nonneg _)).trans_eq (one_mul _))
        ((mul_le_mul_of_nonneg_right hsqrtOne (abs_nonneg _)).trans_eq (one_mul _))
    rw [show ∑ k, c k * |z k| = 2 * (|γ| * ∑ k, |z k|) by simp only [c, ← Finset.mul_sum]; ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfield (abs_nonneg γ)) (by norm_num)
  have hGbound (z : Sum ι ι → ℝ) (i : ι) : ‖kahaneSumVectorScore a v γ t F' z i‖ ≤ M * Real.exp (∑ k, c k * |z k|) :=
    (hscoreBound (kahaneSumVectorField t z) i i).1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hsum_le z)) hM)
  have hDbound (z : Sum ι ι → ℝ) (i : ι) (k : Sum ι ι) :
      ‖kahaneSumVectorScoreDerivative a v γ t F' F'' z i k‖ ≤ M * Real.exp (∑ j, c j * |z j|) := by
    cases k with
    | inl j =>
      calc _ = Real.sqrt t * ‖kahaneSumVectorFieldScoreDerivative a v γ t F' F'' z i j‖ := by
              rw [kahaneSumVectorScoreDerivative, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ 1 * (M * Real.exp (2 * (|γ| * ∑ l, |kahaneSumVectorField t z l|))) :=
              mul_le_mul hsqrtT (hscoreBound (kahaneSumVectorField t z) i j).2 (norm_nonneg _) zero_le_one
        _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hsum_le z)) hM
    | inr j =>
      calc _ = Real.sqrt (1 - t) * ‖kahaneSumVectorFieldScoreDerivative a v γ t F' F'' z i j‖ := by
              rw [kahaneSumVectorScoreDerivative, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ 1 * (M * Real.exp (2 * (|γ| * ∑ l, |kahaneSumVectorField t z l|))) :=
              mul_le_mul hsqrtOne (hscoreBound (kahaneSumVectorField t z) i j).2 (norm_nonneg _) zero_le_one
        _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hsum_le z)) hM
  have hZae : AEMeasurable Z μ := AEMeasurable.of_eval fun k => by
    cases k with
    | inl i => exact (hX.2.1 i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    | inr i => exact (hY.2.1 i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hScoreAEMeas (i : ι) : AEStronglyMeasurable (fun ω => kahaneSumVectorScore a v γ t F' (Z ω) i) μ :=
    (show Measurable (fun z => kahaneSumVectorScore a v γ t F' z i) by
      dsimp [kahaneSumVectorScore, finiteChaosVectorTestScore]
      fun_prop [kahaneSumVectorField, finiteChaosVectorMass, finiteChaosVectorWeight]).aestronglyMeasurable.comp_aemeasurable hZae
  have hCoordScore (k : Sum ι ι) (i : ι) : Integrable (fun ω => Z ω k * kahaneSumVectorScore a v γ t F' (Z ω) i) μ := by
    refine ((centeredJointlyGaussian_coordinate_mul_abs_linear_exp_integrable μ Z hZ c k).norm.const_mul M).mono'
      (((aemeasurable_pi_iff.mp hZae k).aestronglyMeasurable).mul (hScoreAEMeas i)) (ae_of_all _ fun ω => ?_)
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hGbound (Z ω) i) (abs_nonneg _)).trans_eq (by ring)
  exact kahaneSmoothInterpolation_integrand_nonpos_of_gaussian_ibp
    PX PY X Y hX hY a vX vY ha γ t F' F'' hF'meas hF''meas hF' hF''nonneg
    ht ht1 hvX hvY hcov c (fun _ => by dsimp [c]; positivity) M hM hGbound hDbound
    (fun i => (hEnv.const_mul M).mono' (hScoreAEMeas i) (ae_of_all _ fun ω => hGbound (Z ω) i))
    (fun i => hCoordScore (Sum.inl i) i) (fun i => hCoordScore (Sum.inr i) i)
    (fun i j => (hEnv.const_mul M).mono'
      ((show Measurable (fun z => kahaneSumVectorFieldScoreDerivative a v γ t F' F'' z i j) by
        by_cases hij : i = j <;> simp [kahaneSumVectorFieldScoreDerivative, finiteChaosVectorTestScoreDerivative, hij] <;>
          fun_prop [kahaneSumVectorField, finiteChaosVectorMass, finiteChaosVectorWeight]).aestronglyMeasurable.comp_aemeasurable hZae)
      (ae_of_all _ fun ω => (hscoreBound (kahaneSumVectorField t (Z ω)) i j).2.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hsum_le (Z ω))) hM)))
    (fun i j => (hEnv.const_mul (W ^ 2 * B₂)).mono'
      ((show Measurable (fun z => finiteChaosVectorWeight a v γ (kahaneSumVectorField t z) i *
          finiteChaosVectorWeight a v γ (kahaneSumVectorField t z) j *
          F'' (finiteChaosVectorMass a v γ (kahaneSumVectorField t z))) by
        fun_prop [kahaneSumVectorField, finiteChaosVectorMass, finiteChaosVectorWeight]).aestronglyMeasurable.comp_aemeasurable hZae)
      (ae_of_all _ fun ω => by
        rw [norm_mul, norm_mul]
        have h1 : ‖finiteChaosVectorWeight a v γ (kahaneSumVectorField t (Z ω)) i‖ *
            ‖finiteChaosVectorWeight a v γ (kahaneSumVectorField t (Z ω)) j‖ *
            ‖F'' (finiteChaosVectorMass a v γ (kahaneSumVectorField t (Z ω)))‖ ≤
            (W * Real.exp (|γ| * ∑ k, |kahaneSumVectorField t (Z ω) k|)) *
            (W * Real.exp (|γ| * ∑ k, |kahaneSumVectorField t (Z ω) k|)) * B₂ :=
          mul_le_mul (mul_le_mul (hWeightBound (kahaneSumVectorField t (Z ω)) i)
            (hWeightBound (kahaneSumVectorField t (Z ω)) j) (norm_nonneg _) (by positivity))
            (hF''bound (finiteChaosVectorMass a v γ (kahaneSumVectorField t (Z ω)))) (norm_nonneg _) (by positivity)
        have hsq : Real.exp (|γ| * ∑ k, |kahaneSumVectorField t (Z ω) k|) *
            Real.exp (|γ| * ∑ k, |kahaneSumVectorField t (Z ω) k|) =
            Real.exp (2 * (|γ| * ∑ k, |kahaneSumVectorField t (Z ω) k|)) := by rw [← Real.exp_add]; congr 1; ring
        calc _ ≤ (W * Real.exp (|γ| * ∑ k, |kahaneSumVectorField t (Z ω) k|)) *
              (W * Real.exp (|γ| * ∑ k, |kahaneSumVectorField t (Z ω) k|)) * B₂ := h1
          _ = W ^ 2 * B₂ * Real.exp (2 * (|γ| * ∑ k, |kahaneSumVectorField t (Z ω) k|)) := by rw [← hsq]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hsum_le (Z ω))) (by positivity)))

end DOZZ.Proofs
