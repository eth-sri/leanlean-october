/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.FiniteChaosSmoothKahaneComparison
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped Distributions _root_.ENNReal _root_.NNReal

/-! Gaussian-growth integrability for the smooth Kahane interpolation derivative. -/

private theorem kahaneSumVectorField_abs_sum_le
    {ι : Type*} [Fintype ι]
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) (z : Sum ι ι → ℝ) :
    (∑ i, |kahaneSumVectorField t z i|) ≤ ∑ k, |z k| := by
  classical
  calc
    _ ≤ ∑ i, (|z (Sum.inl i)| + |z (Sum.inr i)|) := by
      apply Finset.sum_le_sum
      intro i hi
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      apply add_le_add
      · calc
          Real.sqrt t * |z (Sum.inl i)| ≤ 1 * |z (Sum.inl i)| :=
            mul_le_mul_of_nonneg_right (by
              have hs := Real.sq_sqrt (le_of_lt ht)
              nlinarith [sq_nonneg (Real.sqrt t - 1)]) (abs_nonneg _)
          _ = |z (Sum.inl i)| := one_mul _
      · calc
          Real.sqrt (1 - t) * |z (Sum.inr i)| ≤ 1 * |z (Sum.inr i)| :=
            mul_le_mul_of_nonneg_right (by
              have hpos : 0 < 1 - t := by linarith
              have hs := Real.sq_sqrt (le_of_lt hpos)
              nlinarith [sq_nonneg (Real.sqrt (1 - t) - 1)]) (abs_nonneg _)
          _ = |z (Sum.inr i)| := one_mul _
    _ = ∑ i, |z (Sum.inl i)| + ∑ i, |z (Sum.inr i)| := by
      rw [Finset.sum_add_distrib]
    _ = ∑ k, |z k| := by simp

set_option linter.style.haveILetI false in
/-- The smooth Kahane Gaussian-IBP derivative is nonpositive under covariance domination when
the first two test derivatives are bounded. All score and score-derivative integrability is
deduced from the finite Gaussian exponential envelope, including singular covariance matrices. -/
theorem kahaneSmoothInterpolation_integrand_nonpos_of_bounded_derivatives
    {ΩX ΩY ι : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]
    [Fintype ι] [DecidableEq ι]
    (PX : Measure ΩX) (PY : Measure ΩY)
    (X : ΩX → ι → ℝ) (Y : ΩY → ι → ℝ)
    (hX : IsCenteredJointlyGaussian PX X) (hY : IsCenteredJointlyGaussian PY Y)
    (a vX vY : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (γ t : ℝ)
    (F' F'' : ℝ → ℝ) (B₁ B₂ : ℝ)
    (hF'meas : Measurable F') (hF''meas : Measurable F'')
    (hF' : ∀ x, HasDerivAt F' (F'' x) x)
    (hF'bound : ∀ x, ‖F' x‖ ≤ B₁)
    (hF''bound : ∀ x, ‖F'' x‖ ≤ B₂)
    (hF''nonneg : ∀ x, 0 ≤ x → 0 ≤ F'' x)
    (ht : 0 < t) (ht1 : t < 1)
    (hvX : ∀ i, vX i = DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω i))
    (hvY : ∀ i, vY i = DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω i))
    (hcov : ∀ i j,
      DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω j) ≤
        DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω j)) :
    ∫ ω, kahaneInterpolatedTestDerivative X Y vX vY a γ F' t ω ∂(PX.prod PY) ≤ 0 := by
  classical
  have hB₁ : 0 ≤ B₁ := by
    by_contra h
    have hneg : B₁ < 0 := lt_of_not_ge h
    have hbound := hF'bound 0
    have hnonneg := norm_nonneg (F' 0)
    linarith
  have hB₂ : 0 ≤ B₂ := by
    by_contra h
    have hneg := lt_of_not_ge h
    have hbound := hF''bound 0
    have hnonneg := norm_nonneg (F'' 0)
    linarith
  letI : IsProbabilityMeasure PX := hX.1
  letI : IsProbabilityMeasure PY := hY.1
  let μ := PX.prod PY
  let v : ι → ℝ := fun i => t * vX i + (1 - t) * vY i
  let Z : ΩX × ΩY → Sum ι ι → ℝ := fun ω k => match k with
    | Sum.inl i => X ω.1 i
    | Sum.inr i => Y ω.2 i
  have hZ :=
    independent_product_concat_isCenteredJointlyGaussian PX PY X Y hX hY
  let c : Sum ι ι → ℝ := fun _ => 2 * |γ|
  have hEnv := centeredJointlyGaussian_abs_linear_exp_integrable μ Z hZ c
  have hCoordEnv (k : Sum ι ι) :=
    centeredJointlyGaussian_coordinate_mul_abs_linear_exp_integrable μ Z hZ c k
  let score : ΩX × ΩY → ι → ℝ := fun ω i =>
    kahaneSumVectorScore a v γ t F' (Z ω) i
  let fieldD : ΩX × ΩY → ι → ι → ℝ := fun ω i j =>
    kahaneSumVectorFieldScoreDerivative a v γ t F' F'' (Z ω) i j
  let K : ΩX × ΩY → ι → ι → ℝ := fun ω i j =>
    finiteChaosVectorWeight a v γ (kahaneSumVectorField t (Z ω)) i *
      finiteChaosVectorWeight a v γ (kahaneSumVectorField t (Z ω)) j *
      F'' (finiteChaosVectorMass a v γ (kahaneSumVectorField t (Z ω)))
  obtain ⟨M, hM, hscoreBound⟩ :=
    finiteChaosVectorTestScore_exp_growth_bounds a v γ B₁ B₂ hB₁ hB₂
      F' F'' hF'bound hF''bound
  have hsum_le (z : Sum ι ι → ℝ) :
      2 * (|γ| * ∑ i, |kahaneSumVectorField t z i|) ≤
        ∑ k, c k * |z k| := by
    have hfield : ∑ i, |kahaneSumVectorField t z i| ≤
        ∑ i, |z (Sum.inl i)| + ∑ i, |z (Sum.inr i)| := by
      refine le_of_le_of_eq (kahaneSumVectorField_abs_sum_le t ht ht1 z) ?_
      simp
    simp only [Fintype.sum_sum_type, c]
    refine le_of_le_of_eq (b := 2 * (|γ| * (∑ i, |z (Sum.inl i)| + ∑ i, |z (Sum.inr i)|))) ?_ ?_
    · gcongr
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hscoreBound' (z : Sum ι ι → ℝ) (i : ι) :
      ‖kahaneSumVectorScore a v γ t F' z i‖ ≤
        M * Real.exp (∑ k, c k * |z k|) := by
    have h := (hscoreBound (kahaneSumVectorField t z) i i).1
    refine le_trans (hscoreBound (kahaneSumVectorField t z) i i).1 ?_
    bound
  have hderivBound' (z : Sum ι ι → ℝ) (i : ι) (k : Sum ι ι) :
      ‖kahaneSumVectorScoreDerivative a v γ t F' F'' z i k‖ ≤
        M * Real.exp (∑ j, c j * |z j|) := by
    cases k with
    | inl j =>
        have hsqrt : Real.sqrt t ≤ 1 := by
          have hs := Real.sq_sqrt (le_of_lt ht)
          nlinarith [sq_nonneg (Real.sqrt t - 1)]
        calc
          ‖Real.sqrt t * kahaneSumVectorFieldScoreDerivative a v γ t F' F'' z i j‖ =
              Real.sqrt t * ‖kahaneSumVectorFieldScoreDerivative a v γ t F' F'' z i j‖ := by
                simp
          _ ≤ Real.sqrt t * (M * Real.exp
              (2 * (|γ| * ∑ l, |kahaneSumVectorField t z l|))) :=
                mul_le_mul_of_nonneg_left
                  (hscoreBound (kahaneSumVectorField t z) i j).2 (Real.sqrt_nonneg _)
          _ ≤ M * Real.exp (2 * (|γ| * ∑ l, |kahaneSumVectorField t z l|)) := le_of_le_of_eq (mul_le_mul_of_nonneg_right hsqrt (by positivity)) (one_mul _)
          _ ≤ M * Real.exp (∑ l, c l * |z l|) := by
                bound
    | inr j =>
        have hsqrt : Real.sqrt (1 - t) ≤ 1 := by
          have hs := Real.sq_sqrt (le_of_lt (by linarith : 0 < 1 - t))
          nlinarith [sq_nonneg (Real.sqrt (1 - t) - 1)]
        calc
          ‖Real.sqrt (1 - t) * kahaneSumVectorFieldScoreDerivative a v γ t F' F'' z i j‖ =
              Real.sqrt (1 - t) *
                ‖kahaneSumVectorFieldScoreDerivative a v γ t F' F'' z i j‖ := by
                  simp
          _ ≤ Real.sqrt (1 - t) * (M * Real.exp
              (2 * (|γ| * ∑ l, |kahaneSumVectorField t z l|))) :=
                mul_le_mul_of_nonneg_left
                  (hscoreBound (kahaneSumVectorField t z) i j).2
                  (Real.sqrt_nonneg _)
          _ ≤ M * Real.exp (2 * (|γ| * ∑ l, |kahaneSumVectorField t z l|)) := le_of_le_of_eq (mul_le_mul_of_nonneg_right hsqrt (by positivity)) (one_mul _)
          _ ≤ M * Real.exp (∑ l, c l * |z l|) := by
                bound
  have hZae : AEMeasurable Z μ := by
    let hfst : MeasurePreserving Prod.fst μ PX := measurePreserving_fst
    let hsnd : MeasurePreserving Prod.snd μ PY := measurePreserving_snd
    apply AEMeasurable.of_eval
    intro k
    cases k with
    | inl i =>
        have hmap := hfst.map_eq ▸ hX.2.1 i
        fun_prop
    | inr i =>
        have hmap := hsnd.map_eq ▸ hY.2.1 i
        fun_prop
  have hScoreMeas : ∀ i, Measurable (fun z => kahaneSumVectorScore a v γ t F' z i) := by
    intro i
    dsimp [kahaneSumVectorScore, finiteChaosVectorTestScore]
    fun_prop [kahaneSumVectorField, finiteChaosVectorMass, finiteChaosVectorWeight]
  have hScoreAEMeas : ∀ i, AEStronglyMeasurable (fun ω => score ω i) μ := by
    intro i
    exact (hScoreMeas i).aestronglyMeasurable.comp_aemeasurable hZae
  let hfst : MeasurePreserving Prod.fst μ PX := measurePreserving_fst
  let hsnd : MeasurePreserving Prod.snd μ PY := measurePreserving_snd
  have hXae (i : ι) : AEMeasurable (X ·.1 i) μ := by
    have hmap := hfst.map_eq ▸ hX.2.1 i
    exact hmap.comp_measurable measurable_fst
  have hYae (i : ι) : AEMeasurable (Y ·.2 i) μ := by
    exact (hsnd.map_eq ▸ hY.2.1 i).comp_measurable measurable_snd
  have hScoreInt : ∀ i, Integrable (fun ω => score ω i) μ := by
    intro i
    apply hEnv.const_mul M |>.mono'
    · fun_prop
    · filter_upwards [] with ω
      bound
  have hXScoreInt : ∀ i, Integrable
      (fun ω => X ω.1 i * score ω i) μ := by
    intro i
    have hCoord := hCoordEnv (Sum.inl i)
    have hMajor : Integrable (fun ω => M * |Z ω (Sum.inl i)| *
        Real.exp (∑ k, c k * |Z ω k|)) μ := by
      have hnorm := hCoord.norm
      convert hnorm.const_mul M using 1
      ext ω
      simp [Real.norm_eq_abs]
      ring
    have hmeas := (hXae i).aestronglyMeasurable.mul (hScoreAEMeas i)
    apply hMajor.mono' hmeas
    filter_upwards [] with ω
    have h := hscoreBound' (Z ω) i
    refine le_of_eq_of_le (b := |X ω.1 i| * ‖score ω i‖) ?_ ?_
    · simp
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left h (abs_nonneg _)) ?_
    ring
  have hYScoreInt : ∀ i, Integrable
      (fun ω => Y ω.2 i * score ω i) μ := by
    intro i
    have hMajor : Integrable (fun ω => M * |Z ω (Sum.inr i)| *
        Real.exp (∑ k, c k * |Z ω k|)) μ := by
      have hnorm := (hCoordEnv (Sum.inr i)).norm
      convert hnorm.const_mul M using 1
      ext ω
      simp [Real.norm_eq_abs]
      ring
    apply hMajor.mono' ((hYae i).aestronglyMeasurable.mul (hScoreAEMeas i))
    filter_upwards [] with ω
    have h := hscoreBound' (Z ω) i
    refine le_of_eq_of_le (b := |Y ω.2 i| * ‖score ω i‖) ?_ ?_
    · simp
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left h (abs_nonneg _)) ?_
    ring
  have hFieldDMeas : ∀ i j, Measurable
      (fun z => kahaneSumVectorFieldScoreDerivative a v γ t F' F'' z i j) := by
    intro i j
    by_cases hij : i = j
    · simp [kahaneSumVectorFieldScoreDerivative,
        finiteChaosVectorTestScoreDerivative, hij]
      fun_prop [kahaneSumVectorField, finiteChaosVectorMass, finiteChaosVectorWeight]
    · simp [kahaneSumVectorFieldScoreDerivative,
        finiteChaosVectorTestScoreDerivative, hij]
      fun_prop [kahaneSumVectorField, finiteChaosVectorMass, finiteChaosVectorWeight]
  have hFieldDAEMeas : ∀ i j, AEStronglyMeasurable
      (fun ω => fieldD ω i j) μ := by
    intro i j
    exact (hFieldDMeas i j).aestronglyMeasurable.comp_aemeasurable hZae
  have hFieldDInt : ∀ i j, Integrable (fun ω => fieldD ω i j) μ := by
    intro i j
    apply hEnv.const_mul M |>.mono'
    · fun_prop
    · filter_upwards [] with ω
      have h := (hscoreBound (kahaneSumVectorField t (Z ω)) i j).2
      trans M * Real.exp
        (2 * (|γ| * ∑ k, |kahaneSumVectorField t (Z ω) k|))
      · assumption
      bound
  obtain ⟨W, hW, hWeightBound⟩ :=
    finiteChaosVectorWeight_absExp_bound a v γ
  let c2 : Sum ι ι → ℝ := fun _ => 2 * |γ|
  have hKMeas : ∀ i j, Measurable (fun z =>
      finiteChaosVectorWeight a v γ (kahaneSumVectorField t z) i *
        finiteChaosVectorWeight a v γ (kahaneSumVectorField t z) j *
        F'' (finiteChaosVectorMass a v γ (kahaneSumVectorField t z))) := by
    intro i j
    fun_prop [kahaneSumVectorField, finiteChaosVectorMass, finiteChaosVectorWeight]
  have hKAEmeas : ∀ i j, AEStronglyMeasurable (fun ω => K ω i j) μ := by
    intro i j
    exact (hKMeas i j).aestronglyMeasurable.comp_aemeasurable hZae
  have hKInt : ∀ i j, Integrable (fun ω => K ω i j) μ := by
    intro i j
    have hEnv2 :=
      centeredJointlyGaussian_abs_linear_exp_integrable μ Z hZ c2
    have hpoint (z : Sum ι ι → ℝ) :
        ‖finiteChaosVectorWeight a v γ (kahaneSumVectorField t z) i *
          finiteChaosVectorWeight a v γ (kahaneSumVectorField t z) j *
          F'' (finiteChaosVectorMass a v γ (kahaneSumVectorField t z))‖ ≤
        W ^ 2 * B₂ * Real.exp (∑ k, c2 k * |z k|) := by
      have hwi := hWeightBound (kahaneSumVectorField t z) i
      have hwj := hWeightBound (kahaneSumVectorField t z) j
      have hfield := kahaneSumVectorField_abs_sum_le t ht ht1 z
      have hexp : 2 * (|γ| * ∑ k, |z k|) = ∑ k, c2 k * |z k| := by
        simp only [Fintype.sum_sum_type, c2]
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        ring
      have hfieldScaled :
          2 * (|γ| * ∑ k, |kahaneSumVectorField t z k|) ≤
            2 * (|γ| * ∑ k, |z k|) := by
        gcongr
      have hproduct :
          ‖finiteChaosVectorWeight a v γ (kahaneSumVectorField t z) i‖ *
              ‖finiteChaosVectorWeight a v γ (kahaneSumVectorField t z) j‖ *
              ‖F'' (finiteChaosVectorMass a v γ (kahaneSumVectorField t z))‖ ≤
            (W * Real.exp (|γ| * ∑ k, |kahaneSumVectorField t z k|)) *
              (W * Real.exp (|γ| * ∑ k, |kahaneSumVectorField t z k|)) * B₂ := by
        apply mul_le_mul
        · gcongr
        · exact hF''bound _
        · positivity
        · positivity
      calc
        _ ≤ (W * Real.exp (|γ| * ∑ k, |kahaneSumVectorField t z k|)) ^ 2 * B₂ := by
          rw [norm_mul, norm_mul]
          linarith
        _ ≤ W ^ 2 * B₂ *
            Real.exp (2 * (|γ| * ∑ k, |kahaneSumVectorField t z k|)) := by
          have hExpSq (x : ℝ) : Real.exp x ^ 2 = Real.exp (2 * x) := by
            rw [pow_two, ← Real.exp_add]
            ring
          grind
        _ ≤ W ^ 2 * B₂ * Real.exp (∑ k, c2 k * |z k|) := by
          bound
    apply hEnv2.const_mul (W ^ 2 * B₂) |>.mono'
    · fun_prop
    · filter_upwards [] with ω
      bound
  have hGbound : ∀ z i,
      ‖kahaneSumVectorScore a v γ t F' z i‖ ≤
        M * Real.exp (∑ k, c k * |z k|) := hscoreBound'
  exact kahaneSmoothInterpolation_integrand_nonpos_of_gaussian_ibp
    PX PY X Y hX hY a vX vY ha γ t F' F'' hF'meas hF''meas hF' hF''nonneg
    ht ht1 hvX hvY hcov c (fun _ => by positivity) M hM hGbound hderivBound' hScoreInt hXScoreInt hYScoreInt
    hFieldDInt hKInt

/-- Dominated differentiation and the Gaussian-IBP calculation together show that a smooth
convex test has nonpositive derivative along an interior finite Kahane interpolation time.
The local domination hypotheses are exactly those consumed by the parametric integral theorem. -/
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
  constructor
  · exact kahaneInterpolatedExpectation_hasDerivAt PX PY X Y vX vY a γ t ε F F' hF
      hε hεleft hεright hMeas hInt hDMeas b hb hbound
  · refine kahaneSmoothInterpolation_integrand_nonpos_of_bounded_derivatives
      PX PY X Y hX hY a vX vY ha γ t F' F'' B₁ B₂ hF'meas hF''meas hF'
      hF'bound hF''bound hF''nonneg (lt_of_lt_of_le hε hεleft) ?_ hvX hvY hcov
    have : 0 < 1 - t := lt_of_lt_of_le hε hεright
    linarith

/-! Uniform pointwise envelopes for finite-chaos interpolation. -/

/-- An interpolated coordinate is controlled by its two absolute endpoint coordinates. -/
theorem kahaneInterpolatedField_abs_le
    (x y t : ℝ) (ht : t ∈ Icc 0 1) :
    |Real.sqrt t * x + Real.sqrt (1 - t) * y| ≤ |x| + |y| := by
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact add_le_add
    (by simpa using mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht.2) (abs_nonneg x))
    (by simpa using mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (show 1 - t ≤ 1 by linarith [ht.1])) (abs_nonneg y))

/-- One Wick exponential is bounded by the common endpoint absolute-exponential envelope. -/
theorem kahaneInterpolatedWick_le_absExp
    {ι : Type*} [Fintype ι]
    (x y vX vY : ι → ℝ) (hvX : ∀ i, 0 ≤ vX i) (hvY : ∀ i, 0 ≤ vY i)
    (γ t : ℝ) (ht : t ∈ Icc 0 1) (i : ι) :
    Real.exp (γ * (Real.sqrt t * x i + Real.sqrt (1 - t) * y i) -
      γ ^ 2 / 2 * (t * vX i + (1 - t) * vY i)) ≤
      Real.exp (|γ| * ∑ j, (|x j| + |y j|)) := by
  classical
  apply Real.exp_le_exp.mpr
  refine le_trans (sub_le_self _ (mul_nonneg (by positivity) (add_nonneg (mul_nonneg ht.1 (hvX i)) (mul_nonneg (by linarith [ht.2]) (hvY i))))) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => |x j| + |y j|)
    (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
    (Finset.mem_univ i)) (abs_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (kahaneInterpolatedField_abs_le _ _ _ ht) (abs_nonneg _))
  simpa only [abs_mul] using le_abs_self
    (γ * (Real.sqrt t * x i + Real.sqrt (1 - t) * y i))

/-- The full mass has one common envelope on the closed interpolation interval. -/
theorem kahaneInterpolatedMass_norm_le_absExp
    {ΩX ΩY ι : Type*} [Fintype ι]
    (X : ΩX → ι → ℝ) (Y : ΩY → ι → ℝ) (vX vY a : ι → ℝ)
    (hvX : ∀ i, 0 ≤ vX i) (hvY : ∀ i, 0 ≤ vY i) (ha : ∀ i, 0 ≤ a i)
    (γ t : ℝ) (ht : t ∈ Icc 0 1) (ω : ΩX × ΩY) :
    ‖kahaneInterpolatedMass X Y vX vY a γ t ω‖ ≤
      (∑ i, a i) * Real.exp (|γ| * ∑ i, (|X ω.1 i| + |Y ω.2 i|)) := by
  classical
  refine le_trans (norm_sum_le _ _) ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha i),
    abs_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (kahaneInterpolatedWick_le_absExp _ _ vX vY hvX hvY γ t ht i) (ha i)

/-- The scalar interpolation score has a polynomial envelope away from the endpoints. -/
theorem kahaneInterpolatedScore_abs_le
    {ι : Type*} [Fintype ι]
    (x y vX vY : ι → ℝ) (γ ε t : ℝ) (hε : 0 < ε)
    (ht : ε ≤ t) (ht' : ε ≤ 1 - t) (i : ι) :
    |γ * (x i / (2 * Real.sqrt t) - y i / (2 * Real.sqrt (1 - t))) -
      γ ^ 2 / 2 * (vX i - vY i)| ≤
      |γ| / (2 * Real.sqrt ε) * (∑ j, (|x j| + |y j|)) +
        γ ^ 2 / 2 * ∑ j, |vX j - vY j| := by
  classical
  have hsε : 0 < 2 * Real.sqrt ε := by positivity
  have hst : 0 < 2 * Real.sqrt t := mul_pos (by norm_num)
    (Real.sqrt_pos.mpr (hε.trans_le ht))
  have hst' : 0 < 2 * Real.sqrt (1 - t) := mul_pos (by norm_num)
    (Real.sqrt_pos.mpr (hε.trans_le ht'))
  have hx : |x i / (2 * Real.sqrt t)| ≤ |x i| / (2 * Real.sqrt ε) := by
    rw [abs_div, abs_of_pos hst]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hsε
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) (by norm_num))
  have hy : |y i / (2 * Real.sqrt (1 - t))| ≤ |y i| / (2 * Real.sqrt ε) := by
    rw [abs_div, abs_of_pos hst']
    exact div_le_div_of_nonneg_left (abs_nonneg _) hsε
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht') (by norm_num))
  have hcoord : |x i| + |y i| ≤ ∑ j, (|x j| + |y j|) :=
    Finset.single_le_sum (f := fun j => |x j| + |y j|)
      (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.mem_univ i)
  have hv : |vX i - vY i| ≤ ∑ j, |vX j - vY j| :=
    Finset.single_le_sum (f := fun j => |vX j - vY j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  trans |γ| * |x i / (2 * Real.sqrt t) - y i / (2 * Real.sqrt (1 - t))| +
    γ ^ 2 / 2 * |vX i - vY i|
  · refine le_of_le_of_eq (b := |γ * (x i / (2 * Real.sqrt t) - y i / (2 * Real.sqrt (1 - t)))| +
      |γ ^ 2 / 2 * (vX i - vY i)|) ?_ ?_
    · grind
    grind
  trans |γ| * (|x i| / (2 * Real.sqrt ε) + |y i| / (2 * Real.sqrt ε)) +
    γ ^ 2 / 2 * |vX i - vY i|
  · apply add_le_add _ le_rfl
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hsub : |x i / (2 * Real.sqrt t) - y i / (2 * Real.sqrt (1 - t))| ≤
        |x i / (2 * Real.sqrt t)| + |y i / (2 * Real.sqrt (1 - t))| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le
        (x i / (2 * Real.sqrt t)) _
    bound
  refine le_of_eq_of_le ?_ (add_le_add
    (mul_le_mul_of_nonneg_left hcoord (by positivity))
    (mul_le_mul_of_nonneg_left hv (by positivity)))
  ring

/-- The common endpoint envelope is integrable for arbitrary, possibly singular Gaussian laws. -/
theorem kahaneEndpointAbsExp_integrable
    {ΩX ΩY ι : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY] [Fintype ι]
    (PX : Measure ΩX) (PY : Measure ΩY)
    (X : ΩX → ι → ℝ) (Y : ΩY → ι → ℝ)
    (hX : DOZZ.IsCenteredJointlyGaussian PX X) (hY : DOZZ.IsCenteredJointlyGaussian PY Y)
    (γ : ℝ) :
    Integrable (fun ω : ΩX × ΩY =>
      Real.exp (|γ| * ∑ i, (|X ω.1 i| + |Y ω.2 i|))) (PX.prod PY) := by
  classical
  let Z : ΩX × ΩY → Sum ι ι → ℝ := fun ω k => match k with
    | Sum.inl i => X ω.1 i
    | Sum.inr i => Y ω.2 i
  simpa [Z, Fintype.sum_sum_type, Finset.sum_add_distrib, Finset.mul_sum, mul_add] using centeredJointlyGaussian_abs_linear_exp_integrable _ Z (independent_product_concat_isCenteredJointlyGaussian PX PY X Y hX hY)
    (fun _ => |γ|)

/-- An absolute coordinate factor times the endpoint envelope remains integrable. -/
theorem kahaneEndpointCoordinateAbsExp_integrable
    {ΩX ΩY ι : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY] [Fintype ι]
    (PX : Measure ΩX) (PY : Measure ΩY)
    (X : ΩX → ι → ℝ) (Y : ΩY → ι → ℝ)
    (hX : DOZZ.IsCenteredJointlyGaussian PX X) (hY : DOZZ.IsCenteredJointlyGaussian PY Y)
    (γ : ℝ) (i : ι) :
    Integrable (fun ω : ΩX × ΩY =>
      (|X ω.1 i| + |Y ω.2 i|) *
        Real.exp (|γ| * ∑ j, (|X ω.1 j| + |Y ω.2 j|))) (PX.prod PY) := by
  classical
  let Z : ΩX × ΩY → Sum ι ι → ℝ := fun ω k => match k with
    | Sum.inl i => X ω.1 i
    | Sum.inr i => Y ω.2 i
  have h (k : Sum ι ι) :=
    (centeredJointlyGaussian_coordinate_mul_abs_linear_exp_integrable
      (PX.prod PY) Z (independent_product_concat_isCenteredJointlyGaussian PX PY X Y hX hY) (fun _ => |γ|) k).abs
  convert (h (.inl i)).add (h (.inr i)) using 1
  funext ω
  simp [Z, abs_mul, abs_of_pos (Real.exp_pos _), Fintype.sum_sum_type,
    Finset.sum_add_distrib, Finset.mul_sum, add_mul, mul_add, Pi.add_apply]

/-- The locally uniform test-derivative envelope is integrable. -/
theorem kahaneInterpolatedDerivativeEnvelope_integrable
    {ΩX ΩY ι : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY] [Fintype ι]
    (PX : Measure ΩX) (PY : Measure ΩY)
    (X : ΩX → ι → ℝ) (Y : ΩY → ι → ℝ)
    (hX : DOZZ.IsCenteredJointlyGaussian PX X) (hY : DOZZ.IsCenteredJointlyGaussian PY Y)
    (vX vY a : ι → ℝ) (γ ε B : ℝ) :
    Integrable (fun ω : ΩX × ΩY =>
      B * (∑ i, a i) * Real.exp (|γ| * ∑ i, (|X ω.1 i| + |Y ω.2 i|)) *
        (|γ| / (2 * Real.sqrt ε) * (∑ i, (|X ω.1 i| + |Y ω.2 i|)) +
          γ ^ 2 / 2 * ∑ i, |vX i - vY i|)) (PX.prod PY) := by
  classical
  have h := (((integrable_finsetSum (Finset.univ : Finset ι)
    (fun i _ => kahaneEndpointCoordinateAbsExp_integrable PX PY X Y hX hY γ i)).const_mul (|γ| / (2 * Real.sqrt ε))).add
    ((kahaneEndpointAbsExp_integrable PX PY X Y hX hY γ).const_mul (γ ^ 2 / 2 * ∑ i, |vX i - vY i|))).const_mul (B * ∑ i, a i)
  apply h.congr
  filter_upwards [] with ω
  simp [Pi.add_apply, ← Finset.sum_mul]
  ring

/-! Endpoint Kahane comparison for smooth convex tests with bounded derivatives. -/

/-- Smooth convex tests with bounded first and second derivatives satisfy finite Kahane order. -/
theorem kahane_finite_smooth_convex
    {ΩX ΩY ι : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY] [Fintype ι]
    (PX : Measure ΩX) (PY : Measure ΩY)
    (X : ΩX → ι → ℝ) (Y : ΩY → ι → ℝ)
    (hX : DOZZ.IsCenteredJointlyGaussian PX X) (hY : DOZZ.IsCenteredJointlyGaussian PY Y)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (γ : ℝ)
    (F F' F'' : ℝ → ℝ) (B₁ B₂ : ℝ)
    (hF : ∀ x, HasDerivAt F (F' x) x) (hF' : ∀ x, HasDerivAt F' (F'' x) x)
    (hF''meas : Measurable F'') (hB₁ : ∀ x, ‖F' x‖ ≤ B₁)
    (hB₂ : ∀ x, ‖F'' x‖ ≤ B₂) (hF''nonneg : ∀ x, 0 ≤ x → 0 ≤ F'' x)
    (hcov : ∀ i j,
      DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω j) ≤
        DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω j)) :
    (∫ ω, F (DOZZ.finiteChaosMass PX X a γ ω) ∂PX) ≤
      ∫ ω, F (DOZZ.finiteChaosMass PY Y a γ ω) ∂PY := by
  classical
  let : IsProbabilityMeasure PX := hX.1
  let : IsProbabilityMeasure PY := hY.1
  let μ := PX.prod PY
  let vX : ι → ℝ := fun i => DOZZ.gaussianVariance PX (fun ω => X ω i)
  let vY : ι → ℝ := fun i => DOZZ.gaussianVariance PY (fun ω => Y ω i)
  let M : ℝ → ΩX × ΩY → ℝ := kahaneInterpolatedMass X Y vX vY a γ
  let T : ℝ → ΩX × ΩY → ℝ := fun t ω => F (M t ω)
  let D := kahaneInterpolatedTestDerivative X Y vX vY a γ F'
  let φ : ℝ → ℝ := fun t => ∫ ω, T t ω ∂μ
  have hFcont : Continuous F := continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt
  have hF'cont : Continuous F' := continuous_iff_continuousAt.mpr fun x => (hF' x).continuousAt
  have hB₁nonneg : 0 ≤ B₁ := (norm_nonneg (F' 0)).trans (hB₁ 0)
  have hvX (i : ι) : 0 ≤ vX i := by
    exact integral_nonneg fun ω => mul_self_nonneg _
  have hvY (i : ι) : 0 ≤ vY i := by
    exact integral_nonneg fun ω => mul_self_nonneg _
  have hV :=
    (aemeasurable_pi_iff.mpr hX.2.1).comp_fst.prodMk
      (aemeasurable_pi_iff.mpr hY.2.1).comp_snd
  have hT (s : ℝ) :=
    (hFcont.measurable.comp_aemeasurable (by
      have h : Measurable (fun z : (ι → ℝ) × (ι → ℝ) =>
          ∑ i, a i * Real.exp (γ * (Real.sqrt s * z.1 i + Real.sqrt (1 - s) * z.2 i) -
            γ ^ 2 / 2 * (s * vX i + (1 - s) * vY i))) := by fun_prop
      simpa only [Function.comp_def, M, kahaneInterpolatedMass] using h.comp_aemeasurable hV)).aestronglyMeasurable
  have hD (s : ℝ) : AEStronglyMeasurable (D s) μ := by
    have h : Measurable (fun z : (ι → ℝ) × (ι → ℝ) =>
        kahaneInterpolatedTestDerivative (fun x => x) (fun x => x) vX vY a γ F' s z) := by
      unfold kahaneInterpolatedTestDerivative kahaneInterpolatedMass
      fun_prop
    change AEStronglyMeasurable (fun ω => D s ω) μ
    simpa only [Function.comp_def, D, kahaneInterpolatedTestDerivative, kahaneInterpolatedMass] using
      (h.comp_aemeasurable hV).aestronglyMeasurable
  have hFgrowth (x : ℝ) : ‖F x‖ ≤ ‖F 0‖ + B₁ * ‖x‖ := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (hF y).hasDerivWithinAt)
      (fun y _ => hB₁ y) convex_univ (mem_univ 0) (mem_univ x)
    simp only [sub_zero] at h
    trans ‖F x - F 0‖ + ‖F 0‖
    · simpa using norm_add_le (F x - F 0) (F 0)
    linarith
  let b : ΩX × ΩY → ℝ := fun ω => ‖F 0‖ + B₁ * (∑ i, a i) *
    Real.exp (|γ| * ∑ i, (|X ω.1 i| + |Y ω.2 i|))
  have hb : Integrable b μ := (integrable_const _).add
    ((kahaneEndpointAbsExp_integrable PX PY X Y hX hY γ).const_mul (B₁ * ∑ i, a i))
  have hbound (s : ℝ) (hs : s ∈ Icc 0 1) (ω : ΩX × ΩY) : ‖T s ω‖ ≤ b ω := by
    refine le_trans (hFgrowth _) ?_
    apply add_le_add le_rfl
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (kahaneInterpolatedMass_norm_le_absExp X Y vX vY a hvX hvY ha γ s hs ω) hB₁nonneg
  have hInt (s : ℝ) (hs : s ∈ Icc 0 1) :=
    hb.mono' (hT s) (ae_of_all _ (hbound s hs))
  have hcont : ContinuousOn φ (Icc 0 1) := by
    apply continuousOn_of_dominated (fun s _ => hT s) (fun s hs => ae_of_all _ (hbound s hs)) hb
    filter_upwards [] with ω
    refine (hFcont.comp ?_).continuousOn
    dsimp [M, kahaneInterpolatedMass]
    fun_prop
  have hderiv (t : ℝ) (ht : t ∈ Ioo 0 1) :
      HasDerivAt φ (∫ ω, D t ω ∂μ) t ∧ (∫ ω, D t ω ∂μ) ≤ 0 := by
    let ε : ℝ := min t (1 - t) / 4
    have htpos : 0 < t := ht.1
    have htpos' : 0 < 1 - t := by linarith [ht.2]
    have hε : 0 < ε := by positivity
    have hεt : 4 * ε ≤ t := by dsimp [ε]; linarith [min_le_left t (1 - t)]
    have hεt' : 4 * ε ≤ 1 - t := by dsimp [ε]; linarith [min_le_right t (1 - t)]
    let db : ΩX × ΩY → ℝ := fun ω => B₁ * (∑ i, a i) *
      Real.exp (|γ| * ∑ i, (|X ω.1 i| + |Y ω.2 i|)) *
        (|γ| / (2 * Real.sqrt ε) * (∑ i, (|X ω.1 i| + |Y ω.2 i|)) +
          γ ^ 2 / 2 * ∑ i, |vX i - vY i|)
    have hdb := kahaneInterpolatedDerivativeEnvelope_integrable
      PX PY X Y hX hY vX vY a γ ε B₁
    refine kahaneSmoothInterpolationExpectation_hasDerivAt_nonpos
      PX PY X Y hX hY a vX vY ha γ t ε F F' F'' B₁ B₂ hF hF'
      hF'cont.measurable hF''meas hB₁ hB₂ hF''nonneg hε (by linarith) (by linarith)
      (Filter.Eventually.of_forall hT) (hInt t ⟨ht.1.le, ht.2.le⟩) (hD t)
      db hdb ?_ (fun _ => rfl) (fun _ => rfl) hcov
    filter_upwards [] with ω s hs
    have hsabs : |s - t| < ε := by assumption
    have hsleft : ε ≤ s := by grind
    have hsright : ε ≤ 1 - s := by linarith [(abs_lt.mp hsabs).2]
    /- A bounded test derivative yields a locally uniform derivative envelope. -/
    classical
    let E := Real.exp (|γ| * ∑ i, (|X ω.1 i| + |Y ω.2 i|))
    let D := |γ| / (2 * Real.sqrt ε) * (∑ i, (|X ω.1 i| + |Y ω.2 i|)) +
      γ ^ 2 / 2 * ∑ i, |vX i - vY i|
    unfold kahaneInterpolatedTestDerivative
    rw [norm_mul]
    calc
      _ ≤ B₁ * ∑ i, ‖a i * Real.exp _ * _‖ :=
        mul_le_mul (hB₁ _) (norm_sum_le _ _) (norm_nonneg _) hB₁nonneg
      _ ≤ B₁ * ∑ i, a i * E * D := by
        apply mul_le_mul_of_nonneg_left _ hB₁nonneg
        apply Finset.sum_le_sum
        intro i hi
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (ha i),
          abs_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left
            (kahaneInterpolatedWick_le_absExp (X ω.1) (Y ω.2) vX vY hvX hvY γ s ⟨hε.le.trans hsleft, by linarith⟩ i) (ha i))
          (kahaneInterpolatedScore_abs_le (X ω.1) (Y ω.2) vX vY γ ε s hε hsleft hsright i)
          (abs_nonneg _) (mul_nonneg (ha i) (Real.exp_nonneg _))
      _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
  have hend := kahaneInterpolation_endpoint_le_of_derivative φ
    _ hcont (fun t ht => (hderiv t ht).1)
    (fun t ht => (hderiv t ht).2)
  have hzero : φ 0 = ∫ ω, F (DOZZ.finiteChaosMass PY Y a γ ω) ∂PY := by
    dsimp [φ, T, M, μ, kahaneInterpolatedMass]
    simp only [Real.sqrt_zero, Real.sqrt_one, zero_mul, one_mul, zero_add,
      sub_zero]
    change (∫ ω : ΩX × ΩY, F (DOZZ.finiteChaosMass PY Y a γ ω.2) ∂PX.prod PY) = _
    simpa only [probReal_univ, one_smul] using
      integral_fun_snd (μ := PX) (fun ω => F (DOZZ.finiteChaosMass PY Y a γ ω))
  have hone : φ 1 = ∫ ω, F (DOZZ.finiteChaosMass PX X a γ ω) ∂PX := by
    dsimp [φ, T, M, μ, kahaneInterpolatedMass]
    simp only [Real.sqrt_zero, Real.sqrt_one, zero_mul, one_mul, add_zero, sub_self]
    change (∫ ω : ΩX × ΩY, F (DOZZ.finiteChaosMass PX X a γ ω.1) ∂PX.prod PY) = _
    simpa only [probReal_univ, one_smul] using
      integral_fun_fst (ν := PY) (fun ω => F (DOZZ.finiteChaosMass PX X a γ ω))
  rwa [hone, hzero] at hend

/-! Finite Kahane comparison for finite maxima of affine tests. -/

/-- An affine maximum applied to an integrable mass is integrable. -/
theorem affineMax_comp_integrable
    {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    (P : Measure Ω) [IsFiniteMeasure P] (m : Ω → ℝ) (hm : Integrable m P)
    (a b : κ → ℝ) : Integrable (fun ω => affineMax a b (m ω)) P := by
  have affineMax_continuous : Continuous (affineMax a b) := by
    classical
    exact Continuous.finset_sup'_apply Finset.univ_nonempty (fun i _ => by fun_prop)
  obtain ⟨C, hC, hbound⟩ := affineMax_linear_growth a b
  apply ((hm.norm.add (integrable_const 1)).const_mul C).mono'
    ((affineMax_continuous).measurable.comp_aemeasurable hm.aemeasurable).aestronglyMeasurable
  exact ae_of_all _ fun ω => hbound _

/-- Smooth affine maxima converge in expectation for any integrable mass. -/
theorem affineSoftMax_integral_tendsto
    {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    (P : Measure Ω) [IsFiniteMeasure P] (m : Ω → ℝ) (hm : Integrable m P)
    (a b : κ → ℝ) :
    Tendsto (fun n : ℕ => ∫ ω, affineSoftMax a b ((n : ℝ) + 1) (m ω) ∂P) atTop
      (𝓝 (∫ ω, affineMax a b (m ω) ∂P)) := by
  obtain ⟨C, hC, hbound⟩ := affineMax_linear_growth a b
  let L : ℝ := Real.log (Fintype.card κ : ℝ)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hboundInt :=
    ((hm.norm.add (integrable_const 1)).const_mul C).add (integrable_const L)
  apply tendsto_integral_of_dominated_convergence (fun ω => C * (‖m ω‖ + 1) + L)
  · intro n
    have hcont : Continuous (affineSoftMax a b ((n : ℝ) + 1)) :=
      continuous_iff_continuousAt.mpr fun x =>
        (affineSoftMax_hasDerivAt a b _ x (by positivity)).continuousAt
    fun_prop
  · exact hboundInt
  · intro n
    filter_upwards [] with ω
    have h := affineSoftMax_bounds a b ((n : ℝ) + 1) (m ω) (by positivity)
    have herr : L / (n + 1) ≤ L := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [hL, (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
    have habs : |affineSoftMax a b ((n : ℝ) + 1) (m ω)| ≤
        |affineMax a b (m ω)| + L := by
      rw [abs_le]
      constructor
      · linarith only [h.1, hL, neg_le_abs (affineMax a b (m ω))]
      · linarith only [h.2, herr, le_abs_self (affineMax a b (m ω))]
    exact habs.trans (add_le_add (by bound) le_rfl)
  · exact ae_of_all _ fun ω => affineSoftMax_tendsto a b _

/-- Finite maxima of affine functions have the covariance-ordered Kahane expectation inequality. -/
theorem kahane_finite_affine_max
    {ΩX ΩY ι κ : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]
    [Fintype ι] [Fintype κ] [Nonempty κ]
    (PX : Measure ΩX) (PY : Measure ΩY)
    (X : ΩX → ι → ℝ) (Y : ΩY → ι → ℝ)
    (hX : DOZZ.IsCenteredJointlyGaussian PX X) (hY : DOZZ.IsCenteredJointlyGaussian PY Y)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (γ : ℝ) (c d : κ → ℝ)
    (hcov : ∀ i j,
      DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω j) ≤
        DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω j)) :
    (∫ ω, affineMax c d (DOZZ.finiteChaosMass PX X a γ ω) ∂PX) ≤
      ∫ ω, affineMax c d (DOZZ.finiteChaosMass PY Y a γ ω) ∂PY := by
  let : IsProbabilityMeasure PX := hX.1
  let : IsProbabilityMeasure PY := hY.1
  have horder (n : ℕ) :
      (∫ ω, affineSoftMax c d ((n : ℝ) + 1) (DOZZ.finiteChaosMass PX X a γ ω) ∂PX) ≤
        ∫ ω, affineSoftMax c d ((n : ℝ) + 1) (DOZZ.finiteChaosMass PY Y a γ ω) ∂PY := by
    have hβ : 0 < (n : ℝ) + 1 := by positivity
    obtain ⟨B₁, B₂, hB₁, hB₂, hnonneg⟩ := affineSoftMax_derivative_bounds c d _ hβ.le
    apply kahane_finite_smooth_convex PX PY X Y hX hY a ha γ
      _ _ _
      B₁ B₂ (affineSoftMax_hasDerivAt c d _ · hβ.ne')
      (affineSoftMaxDeriv_hasDerivAt c d _) _ hB₁ hB₂
      (fun x _ => hnonneg x) hcov
    unfold affineSoftMaxSecondDeriv affineSoftMaxSum
      affineSoftMaxSlopeSum affineSoftMaxSlopeSquareSum
    fun_prop
  exact le_of_tendsto_of_tendsto
    (affineSoftMax_integral_tendsto PX _ (finiteChaosMass_integral PX X hX a γ).1 c d)
    (affineSoftMax_integral_tendsto PY _ (finiteChaosMass_integral PY Y hY a γ).1 c d) (Filter.Eventually.of_forall horder)

/-! Affine maxima preserve convergence in mean. -/

/-- A maximum of finitely many affine functions has a global Lipschitz bound. -/
theorem affineMax_abs_sub_le
    {κ : Type*} [Fintype κ] [Nonempty κ] (a b : κ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y,
      |affineMax a b x - affineMax a b y| ≤ C * |x - y| := by
  classical
  let C := ∑ i : κ, |a i|
  have ha (i : κ) :=
    Finset.single_le_sum (f := fun j => |a j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hbound (x y : ℝ) : affineMax a b x ≤ affineMax a b y + C * |x - y| := by
    apply Finset.sup'_le
    intro i hi
    have hdiff : a i * (x - y) ≤ C * |x - y| :=
      (le_abs_self _).trans (by rw [abs_mul]; bound)
    linarith only [(affineMax_le a b y i), hdiff]
  refine ⟨C, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun x y => ?_⟩
  rw [abs_le]
  have hxy := hbound x y
  have hyx := hbound y x
  grind

/-- Convergence in mean of real masses implies convergence of affine-max expectations. -/
theorem affineMax_integral_tendsto_of_L1
    {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    (P : Measure Ω) [IsFiniteMeasure P] (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hf : ∀ n, Integrable (f n) P) (hg : Integrable g P)
    (hL1 : Tendsto (fun n => ∫ ω, |f n ω - g ω| ∂P) atTop (𝓝 0))
    (a b : κ → ℝ) :
    Tendsto (fun n => ∫ ω, affineMax a b (f n ω) ∂P) atTop
      (𝓝 (∫ ω, affineMax a b (g ω) ∂P)) := by
  obtain ⟨C, hC, hbound⟩ := affineMax_abs_sub_le a b
  have hI (n : ℕ) := affineMax_comp_integrable P (f n) (hf n) a b
  have hJ := affineMax_comp_integrable P g hg a b
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    (by simpa using hL1.const_mul C)
  rw [← integral_sub (hI n) hJ, ← integral_const_mul _ _]
  exact le_trans (norm_integral_le_integral_norm _) (integral_mono ((hI n).sub hJ).norm (((hf n).sub hg).abs.const_mul C)
    (fun ω => by bound))

/-! Closure of affine-maximum comparison under arbitrary integrable convex tests. -/

/-- The maximum of the first `n+1` supporting affine functions. -/
def initialAffineMax (a b : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  affineMax (fun i : Fin (n + 1) => a i.val) (fun i : Fin (n + 1) => b i.val) x

theorem initialAffineMax_mono (a b : ℕ → ℝ) (x : ℝ) :
    Monotone (initialAffineMax a b · x) := by
  classical
  intro n m hnm
  unfold initialAffineMax affineMax
  refine Finset.sup'_le Finset.univ_nonempty _ ?_
  intro i hi
  exact affineMax_le (fun i : Fin (m + 1) => a i.val)
    (fun i : Fin (m + 1) => b i.val) x ⟨i.val, by omega⟩

theorem initialAffineMax_zero_le (a b : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    a 0 * x + b 0 ≤ initialAffineMax a b n x :=
  affineMax_le (fun i : Fin (n + 1) => a i.val)
    (fun i : Fin (n + 1) => b i.val) x 0

theorem initialAffineMax_tendsto
    (a b : ℕ → ℝ) (x z : ℝ) (hle : ∀ n, a n * x + b n ≤ z)
    (hsup : (⨆ n, a n * x + b n) = z) :
    Tendsto (initialAffineMax a b · x) atTop (𝓝 z) := by
  classical
  have hHle (n : ℕ) : initialAffineMax a b n x ≤ z := Finset.sup'_le Finset.univ_nonempty _ (fun i _ => hle i.val)
  have hbdd : BddAbove (range (initialAffineMax a b · x)) :=
    ⟨z, fun y ⟨n, hn⟩ => hn ▸ hHle n⟩
  have hHeq : (⨆ n, initialAffineMax a b n x) = z := by
    apply le_antisymm (ciSup_le hHle)
    rw [← hsup]
    apply ciSup_le
    intro n
    exact (affineMax_le _
      _ x ⟨n, by omega⟩).trans (le_ciSup hbdd n)
  simpa [hHeq] using tendsto_atTop_ciSup (initialAffineMax_mono a b x) hbdd

/-- On positive integrable masses of equal mean, affine-maximum order implies comparison and
integrability for every convex test whose expectation on the larger side is integrable. -/
theorem convex_comparison_of_affine_max_order
    {ΩX ΩY : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]
    (PX : Measure ΩX) (PY : Measure ΩY) [IsProbabilityMeasure PX] [IsProbabilityMeasure PY]
    (MX : ΩX → ℝ) (MY : ΩY → ℝ) (hMX : Integrable MX PX) (hMY : Integrable MY PY)
    (hMXpos : ∀ᵐ ω ∂PX, 0 < MX ω) (hMYpos : ∀ᵐ ω ∂PY, 0 < MY ω)
    (hmean : (∫ ω, MX ω ∂PX) = ∫ ω, MY ω ∂PY)
    (horder : ∀ (n : ℕ) (a b : Fin (n + 1) → ℝ),
      (∫ ω, affineMax a b (MX ω) ∂PX) ≤ ∫ ω, affineMax a b (MY ω) ∂PY)
    (F : ℝ → ℝ) (hF : Measurable F) (hconvex : ConvexOn ℝ (Ici 0) F)
    (hIY : Integrable (fun ω => F (MY ω)) PY) :
    Integrable (fun ω => F (MX ω)) PX ∧
      (∫ ω, F (MX ω) ∂PX) ≤ ∫ ω, F (MY ω) ∂PY := by
  classical
  obtain ⟨a, b, hle, hsup⟩ := convex_positive_countable_affine_minorants F hconvex
  let LX : ΩX → ℝ := (a 0 * MX · + b 0)
  let LY : ΩY → ℝ := (a 0 * MY · + b 0)
  have hLX : Integrable LX PX := (hMX.const_mul _).add (integrable_const _)
  have hLY : Integrable LY PY := (hMY.const_mul _).add (integrable_const _)
  have hLeq : (∫ ω, LX ω ∂PX) = ∫ ω, LY ω ∂PY := by
    rw [integral_add (hMX.const_mul _) (integrable_const _),
      integral_add (hMY.const_mul _) (integrable_const _), integral_const_mul,
      integral_const_mul, hmean]
    simp
  let GX : ℕ → ΩX → ℝ := fun n ω => initialAffineMax a b n (MX ω) - LX ω
  let GY : ℕ → ΩY → ℝ := fun n ω => initialAffineMax a b n (MY ω) - LY ω
  let GXlim : ΩX → ℝ := fun ω => F (MX ω) - LX ω
  let GYlim : ΩY → ℝ := fun ω => F (MY ω) - LY ω
  have hGXint (n : ℕ) : Integrable (GX n) PX :=
    (affineMax_comp_integrable PX MX hMX (fun i : Fin (n + 1) => a i.val)
      (fun i : Fin (n + 1) => b i.val)).sub hLX
  have hGYint (n : ℕ) : Integrable (GY n) PY :=
    (affineMax_comp_integrable PY MY hMY (fun i : Fin (n + 1) => a i.val)
      (fun i : Fin (n + 1) => b i.val)).sub hLY
  have hGXnonneg (n : ℕ) (ω : ΩX) : 0 ≤ GX n ω :=
    sub_nonneg.mpr (initialAffineMax_zero_le a b n _)
  have hGYnonneg (n : ℕ) (ω : ΩY) : 0 ≤ GY n ω :=
    sub_nonneg.mpr (initialAffineMax_zero_le a b n _)
  have hGXlimnonneg : 0 ≤ᵐ[PX] GXlim := by
    filter_upwards [hMXpos] with ω hω
    exact sub_nonneg.mpr (hle 0 _ hω)
  have hGYlimnonneg : 0 ≤ᵐ[PY] GYlim := by
    filter_upwards [hMYpos] with ω hω
    exact sub_nonneg.mpr (hle 0 _ hω)
  have hGYlimint : Integrable GYlim PY := hIY.sub hLY
  have hGXorder (n : ℕ) : (∫ ω, GX n ω ∂PX) ≤ ∫ ω, GY n ω ∂PY := by
    have h := horder n (fun i => a i.val) (fun i => b i.val)
    change (∫ ω, initialAffineMax a b n (MX ω) ∂PX) ≤
      ∫ ω, initialAffineMax a b n (MY ω) ∂PY at h
    rw [integral_sub, integral_sub]
    · linarith
    · exact affineMax_comp_integrable PY MY hMY _ _
    · exact hLY
    · exact affineMax_comp_integrable PX MX hMX _ _
    · exact hLX
  have hGXlinorder (n : ℕ) : (∫⁻ ω, ENNReal.ofReal (GX n ω) ∂PX) ≤
      ∫⁻ ω, ENNReal.ofReal (GYlim ω) ∂PY := by
    rw [(ofReal_integral_eq_lintegral_ofReal (hGXint n) (ae_of_all _ (hGXnonneg n))).symm]
    refine le_trans (ENNReal.ofReal_le_ofReal (hGXorder n)) ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hGYint n) (ae_of_all _ (hGYnonneg n))]
    apply lintegral_mono_ae
    filter_upwards [hMYpos] with ω hω
    apply ENNReal.ofReal_le_ofReal
    apply sub_le_sub_right
    exact Finset.sup'_le Finset.univ_nonempty _ (fun i _ => hle i.val _ hω)
  have hGXmono : ∀ᵐ ω ∂PX, Monotone (fun n => ENNReal.ofReal (GX n ω)) := by
    filter_upwards [] with ω n m hnm
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (initialAffineMax_mono a b (MX ω) hnm) _)
  have hlimit := lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (hGXint n).aemeasurable.ennreal_ofReal) hGXmono (by
      filter_upwards [hMXpos] with ω hω
      exact ENNReal.tendsto_ofReal ((initialAffineMax_tendsto a b _ _
        (fun n => hle n _ hω) (hsup _ hω)).sub_const _))
  have hL : (∫⁻ ω, ENNReal.ofReal (GXlim ω) ∂PX) ≤
      ∫⁻ ω, ENNReal.ofReal (GYlim ω) ∂PY :=
    le_of_tendsto hlimit (Filter.Eventually.of_forall hGXlinorder)
  have hGXlimint : Integrable GXlim PX := by
    refine ⟨((hF.comp_aemeasurable hMX.aemeasurable).sub hLX.aemeasurable).aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal hGXlimnonneg).mpr
    exact hL.trans_lt ((hasFiniteIntegral_iff_ofReal hGYlimnonneg).mp hGYlimint.hasFiniteIntegral)
  have hIX : Integrable (fun ω => F (MX ω)) PX := by
    apply (hGXlimint.add hLX).congr
    filter_upwards [] with ω
    exact sub_add_cancel _ _
  refine ⟨hIX, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hGXlimint hGXlimnonneg,
    ← ofReal_integral_eq_lintegral_ofReal hGYlimint hGYlimnonneg] at hL
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hL
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hGXlimnonneg),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hGYlimnonneg)] at hreal
  rw [integral_sub hIX hLX, integral_sub hIY hLY] at hreal
  linarith

/-! Continuum covariance comparison for finite maxima of affine tests. -/

/-- Spatial sampling transfers the finite affine-max Kahane comparison to normalized field
masses. Joint integrability ensures convergence in mean of the sampled masses. -/
theorem kahane_field_normalized_affine_max
    {ΩX ΩY S κ : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]
    [MeasurableSpace S] [Nonempty S] [Fintype κ] [Nonempty κ]
    (PX : Measure ΩX) (PY : Measure ΩY) (Φ : ΩX → S → ℝ) (Ψ : ΩY → S → ℝ)
    (hΦ : DOZZ.IsCenteredGaussianField PX Φ) (hΨ : DOZZ.IsCenteredGaussianField PY Ψ)
    (ν : FiniteMeasure S) (hν : ν ≠ 0) (h : S → ℝ≥0) (hh : Measurable h)
    (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c) (γ : ℝ) (a b : κ → ℝ)
    (hcov : ∀ᵐ q ∂(ν : Measure S).prod ν,
      DOZZ.gaussianCovariance PX (fun ω => Φ ω q.1) (fun ω => Φ ω q.2) ≤
        DOZZ.gaussianCovariance PY (fun ω => Ψ ω q.1) (fun ω => Ψ ω q.2))
    (hdiag : ∀ᵐ x ∂(ν : Measure S),
      DOZZ.gaussianVariance PX (fun ω => Φ ω x) ≤
        DOZZ.gaussianVariance PY (fun ω => Ψ ω x)) :
    (∫ ω, affineMax a b (∫ x, fieldWickDensity PX Φ h γ ω x
      ∂(ν.normalize : Measure S)) ∂PX) ≤
      ∫ ω, affineMax a b (∫ x, fieldWickDensity PY Ψ h γ ω x
        ∂(ν.normalize : Measure S)) ∂PY := by
  classical
  have : IsProbabilityMeasure PX := (hΦ.2 0 (fun i : Fin 0 => Fin.elim0 i)).1
  have : IsProbabilityMeasure PY := (hΨ.2 0 (fun i : Fin 0 => Fin.elim0 i)).1
  let ρ : Measure S := ν.normalize
  let Q := Measure.infinitePi (fun _ : ℕ => ρ)
  let fX := fieldWickDensity PX Φ h γ
  let fY := fieldWickDensity PY Ψ h γ
  let mX : ΩX → ℝ := fun ω => ∫ x, fX ω x ∂ρ
  let mY : ΩY → ℝ := fun ω => ∫ x, fY ω x ∂ρ
  let avgX : ℕ → ΩX × (ℕ → S) → ℝ :=
    fun n p => (n : ℝ)⁻¹ * ∑ i : Fin n, fX p.1 (p.2 i.val)
  let avgY : ℕ → ΩY × (ℕ → S) → ℝ :=
    fun n p => (n : ℝ)⁻¹ * ∑ i : Fin n, fY p.1 (p.2 i.val)
  have hfX := (fieldWickDensity_integrable_mean PX Φ hΦ ν h hh hhb γ).1
  have hfY := (fieldWickDensity_integrable_mean PY Ψ hΨ ν h hh hhb γ).1
  have hmX := hfX.integral_prod_left
  have hmY := hfY.integral_prod_left
  have havgX (n : ℕ) :=
    spatial_empirical_average_integrable PX ρ fX hfX n
  have havgY (n : ℕ) :=
    spatial_empirical_average_integrable PY ρ fY hfY n
  have hIX (n : ℕ) := affineMax_comp_integrable (PX.prod Q) (avgX n) (havgX n) a b
  have hIY (n : ℕ) := affineMax_comp_integrable (PY.prod Q) (avgY n) (havgY n) a b
  have hformulaX (n : ℕ) (ω : ΩX) (u : ℕ → S) :
      DOZZ.finiteChaosMass PX (fun ω (i : Fin n) => Φ ω (u i.val))
        (fun i => (n : ℝ)⁻¹ * (h (u i.val) : ℝ)) γ ω = avgX n (ω, u) := by
    simp [DOZZ.finiteChaosMass, avgX, fX, fieldWickDensity, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hformulaY (n : ℕ) (ω : ΩY) (u : ℕ → S) :
      DOZZ.finiteChaosMass PY (fun ω (i : Fin n) => Ψ ω (u i.val))
        (fun i => (n : ℝ)⁻¹ * (h (u i.val) : ℝ)) γ ω = avgY n (ω, u) := by
    simp [DOZZ.finiteChaosMass, avgY, fY, fieldWickDensity, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have horder (n : ℕ) : (∫ p, affineMax a b (avgX n p) ∂(PX.prod Q)) ≤
      ∫ p, affineMax a b (avgY n p) ∂(PY.prod Q) := by
    rw [integral_prod_symm _ (hIX n), integral_prod_symm _ (hIY n)]
    apply integral_mono_ae (hIX n).integral_prod_right (hIY n).integral_prod_right
    filter_upwards [centeredGaussianField_covariance_order_samples PX PY Φ Ψ hΦ hΨ ν hν hcov hdiag n] with u hu
    have hc := kahane_finite_affine_max PX PY
      (fun ω (i : Fin n) => Φ ω (u i.val)) (fun ω (i : Fin n) => Ψ ω (u i.val))
      (hΦ.2 n (u ·.val)) (hΨ.2 n (u ·.val))
      (fun i => (n : ℝ)⁻¹ * (h (u i.val) : ℝ))
      (fun i => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (NNReal.coe_nonneg _)) γ a b hu
    simpa only [hformulaX, hformulaY] using hc
  have hlimit := le_of_tendsto_of_tendsto (affineMax_integral_tendsto_of_L1 (PX.prod Q) avgX (fun p => mX p.1)
    havgX (hmX.comp_fst Q) (spatial_empirical_average_L1 PX ρ fX
      (fieldWickDensity_measurable PX Φ hΦ h hh γ) hfX
      (fun ω x => mul_nonneg (NNReal.coe_nonneg _) (Real.exp_nonneg _))) a b) (affineMax_integral_tendsto_of_L1 (PY.prod Q) avgY (fun p => mY p.1)
    havgY (hmY.comp_fst Q) (spatial_empirical_average_L1 PY ρ fY
      (fieldWickDensity_measurable PY Ψ hΨ h hh γ) hfY
      (fun ω x => mul_nonneg (NNReal.coe_nonneg _) (Real.exp_nonneg _))) a b) (Eventually.of_forall horder)
  have hprodX : (∫ p : ΩX × (ℕ → S), affineMax a b (mX p.1) ∂(PX.prod Q)) =
      ∫ ω, affineMax a b (mX ω) ∂PX := by
    rw [integral_prod _ ((affineMax_comp_integrable PX mX hmX a b).comp_fst Q)]
    simp only [integral_const, probReal_univ, one_smul]
  have hprodY : (∫ p : ΩY × (ℕ → S), affineMax a b (mY p.1) ∂(PY.prod Q)) =
      ∫ ω, affineMax a b (mY ω) ∂PY := by
    rw [integral_prod _ ((affineMax_comp_integrable PY mY hmY a b).comp_fst Q)]
    simp only [integral_const, probReal_univ, one_smul]
  rwa [hprodX, hprodY] at hlimit

/-! Continuum Kahane comparison for all convex real powers. -/

private theorem kahane_field_power_ge_one_nonzero
    {ΩX ΩY S : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]
    [MeasurableSpace S] [Nonempty S]
    (PX : Measure ΩX) (PY : Measure ΩY) (Φ : ΩX → S → ℝ) (Ψ : ΩY → S → ℝ)
    (hΦ : DOZZ.IsCenteredGaussianField PX Φ) (hΨ : DOZZ.IsCenteredGaussianField PY Ψ)
    (ν : FiniteMeasure S) (hν : ν ≠ 0) (h : S → ℝ≥0) (hh : Measurable h)
    (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c) (γ p : ℝ) (hp : 1 ≤ p)
    (hcov : ∀ᵐ q ∂(ν : Measure S).prod ν,
      DOZZ.gaussianCovariance PX (fun ω => Φ ω q.1) (fun ω => Φ ω q.2) ≤
        DOZZ.gaussianCovariance PY (fun ω => Ψ ω q.1) (fun ω => Ψ ω q.2))
    (hdiag : ∀ᵐ x ∂(ν : Measure S),
      DOZZ.gaussianVariance PX (fun ω => Φ ω x) ≤
        DOZZ.gaussianVariance PY (fun ω => Ψ ω x)) :
    ∫⁻ ω, DOZZ.fieldChaosMass PX Φ (ν : Measure S) h γ ω ^ p ∂PX ≤
      ∫⁻ ω, DOZZ.fieldChaosMass PY Ψ (ν : Measure S) h γ ω ^ p ∂PY := by
  classical
  let : IsProbabilityMeasure PX := (hΦ.2 0 Fin.elim0).1
  let : IsProbabilityMeasure PY := (hΨ.2 0 Fin.elim0).1
  by_cases hw0 : ∫ x, (h x : ℝ) ∂(ν.normalize : Measure S) = 0
  · simp_rw [centeredGaussianField_fieldChaosMass_eq_zero_of_zero_weight_integral
      PX Φ ν h hh hhb γ hw0,
      centeredGaussianField_fieldChaosMass_eq_zero_of_zero_weight_integral PY Ψ ν h hh hhb γ hw0]
    simp
  have hwpos :=
    lt_of_le_of_ne (integral_nonneg fun _ => NNReal.coe_nonneg _) (Ne.symm hw0)
  let c := ν.mass
  let mX : ΩX → ℝ := fun ω => c * ∫ x, fieldWickDensity PX Φ h γ ω x
    ∂(ν.normalize : Measure S)
  let mY : ΩY → ℝ := fun ω => c * ∫ x, fieldWickDensity PY Ψ h γ ω x
    ∂(ν.normalize : Measure S)
  have hc : 0 ≤ c := NNReal.coe_nonneg _
  have hmY := ((fieldWickDensity_integrable_mean PY Ψ hΨ ν h hh hhb γ).1.integral_prod_left).const_mul c
  have hmX0 (ω : ΩX) : 0 ≤ mX ω :=
    mul_nonneg hc (integral_nonneg fun _ => mul_nonneg (NNReal.coe_nonneg _) (Real.exp_nonneg _))
  have hmY0 (ω : ΩY) : 0 ≤ mY ω :=
    mul_nonneg hc (integral_nonneg fun _ => mul_nonneg (NNReal.coe_nonneg _) (Real.exp_nonneg _))
  have hrepX : ∀ᵐ ω ∂PX, DOZZ.fieldChaosMass PX Φ (ν : Measure S) h γ ω = ENNReal.ofReal (mX ω) := by
    filter_upwards [centeredGaussianField_ae_integrable_weighted_wick PX Φ hΦ ν h hh hhb γ] with ω hω
    exact fieldChaosMass_eq_ofReal_normalized_integral PX Φ ν h γ ω hω
  have hrepY : ∀ᵐ ω ∂PY, DOZZ.fieldChaosMass PY Ψ (ν : Measure S) h γ ω = ENNReal.ofReal (mY ω) := by
    filter_upwards [centeredGaussianField_ae_integrable_weighted_wick PY Ψ hΨ ν h hh hhb γ] with ω hω
    exact fieldChaosMass_eq_ofReal_normalized_integral PY Ψ ν h γ ω hω
  have hmean : (∫ ω, mX ω ∂PX) = ∫ ω, mY ω ∂PY := by
    simp [mX, mY, integral_const_mul,
      ← integral_prod _ (fieldWickDensity_integrable_mean PX Φ hΦ ν h hh hhb γ).1,
      ← integral_prod _ (fieldWickDensity_integrable_mean PY Ψ hΨ ν h hh hhb γ).1,
      (fieldWickDensity_integrable_mean PX Φ hΦ ν h hh hhb γ).2,
      (fieldWickDensity_integrable_mean PY Ψ hΨ ν h hh hhb γ).2]
  have horder (n : ℕ) (a b : Fin (n + 1) → ℝ) :
      (∫ ω, affineMax a b (mX ω) ∂PX) ≤ ∫ ω, affineMax a b (mY ω) ∂PY := by
    have hscale (x : ℝ) : affineMax (a · * c) b x = affineMax a b (c * x) := by
      unfold affineMax
      congr 1
      funext i
      ring
    have hcmp := kahane_field_normalized_affine_max PX PY Φ Ψ hΦ hΨ ν hν h hh hhb γ
      (fun i => a i * c) b hcov hdiag
    simpa only [hscale] using hcmp
  have hpowY : ∀ᵐ ω ∂PY, DOZZ.fieldChaosMass PY Ψ (ν : Measure S) h γ ω ^ p =
      ENNReal.ofReal (mY ω ^ p) := by
    filter_upwards [hrepY] with ω hω
    rw [hω, ENNReal.ofReal_rpow_of_nonneg (hmY0 ω) (by linarith)]
  rw [lintegral_congr_ae (by
    filter_upwards [hrepX] with ω hω
    rw [hω, ENNReal.ofReal_rpow_of_nonneg (hmX0 ω) (by linarith)]), lintegral_congr_ae hpowY]
  by_cases htop : (∫⁻ ω, ENNReal.ofReal (mY ω ^ p) ∂PY) = ∞
  · exact htop ▸ le_top
  have hF : Measurable (fun x : ℝ => x ^ p) := by fun_prop
  have hIY : Integrable (mY · ^ p) PY := by
    refine ⟨(hF.comp_aemeasurable hmY.aemeasurable).aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => Real.rpow_nonneg (hmY0 ω) p)).2
      (lt_top_iff_ne_top.mpr htop)
  have hcmp := convex_comparison_of_affine_max_order PX PY mX mY (((fieldWickDensity_integrable_mean PX Φ hΦ ν h hh hhb γ).1.integral_prod_left).const_mul c) hmY (by
    filter_upwards [hrepX, centeredGaussianField_fieldChaosMass_pos_ae_of_pos_weight_integral
      PX Φ hΦ ν hν h hh hhb γ hwpos] with ω hω hpω
    rw [hω] at hpω
    exact ENNReal.ofReal_pos.mp hpω) (by
    filter_upwards [hrepY, centeredGaussianField_fieldChaosMass_pos_ae_of_pos_weight_integral
      PY Ψ hΨ ν hν h hh hhb γ hwpos] with ω hω hpω
    rw [hω] at hpω
    exact ENNReal.ofReal_pos.mp hpω)
    hmean horder (fun x => x ^ p) hF (convexOn_rpow hp) hIY
  rw [← ofReal_integral_eq_lintegral_ofReal hcmp.1
      (ae_of_all _ fun ω => Real.rpow_nonneg (hmX0 ω) p),
    ← ofReal_integral_eq_lintegral_ofReal hIY
      (ae_of_all _ fun ω => Real.rpow_nonneg (hmY0 ω) p)]
  exact ENNReal.ofReal_le_ofReal hcmp.2

/-- Continuum Kahane comparison for convex powers, with the diagonal covariance condition
separate from the almost-everywhere off-diagonal condition. -/
theorem kahane_field_power_convex
    {ΩX ΩY S : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY] [MeasurableSpace S]
    (PX : Measure ΩX) (PY : Measure ΩY) (Φ : ΩX → S → ℝ) (Ψ : ΩY → S → ℝ)
    (hΦ : IsCenteredGaussianField PX Φ) (hΨ : IsCenteredGaussianField PY Ψ)
    (ν : Measure S) [IsFiniteMeasure ν] (h : S → ℝ≥0) (hh : Measurable h)
    (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c) (γ p : ℝ) (hp : p ≤ 0 ∨ 1 ≤ p)
    (hcov : ∀ᵐ q ∂ν.prod ν,
      ∫ ω, Φ ω q.1 * Φ ω q.2 ∂PX ≤ ∫ ω, Ψ ω q.1 * Ψ ω q.2 ∂PY)
    (hdiag : ∀ᵐ x ∂ν,
      ∫ ω, Φ ω x ^ 2 ∂PX ≤ ∫ ω, Ψ ω x ^ 2 ∂PY) :
    ∫⁻ ω, fieldChaosMass PX Φ ν h γ ω ^ p ∂PX ≤
      ∫⁻ ω, fieldChaosMass PY Ψ ν h γ ω ^ p ∂PY := by
  rcases hp with hp | hp
  · exact kahane_field_power_nonpos PX PY Φ Ψ hΦ hΨ ν h hh hhb γ p hp hcov hdiag
  classical
  by_cases hν0 : ν = 0
  · simp [DOZZ.fieldChaosMass, hν0, ENNReal.zero_rpow_of_pos (lt_of_lt_of_le zero_lt_one hp)]
  have : Nonempty S := by
    obtain ⟨x, _⟩ := nonempty_of_measure_ne_zero (Measure.measure_univ_ne_zero.mpr hν0)
    exact ⟨x⟩
  let νf : FiniteMeasure S := ⟨ν, inferInstance⟩
  apply kahane_field_power_ge_one_nonzero PX PY Φ Ψ hΦ hΨ νf (by
    intro hzero
    exact hν0 (congrArg (fun μ : FiniteMeasure S => (μ : Measure S)) hzero)) h hh hhb γ p hp
  · assumption
  · simpa [νf, DOZZ.gaussianVariance, DOZZ.gaussianCovariance, pow_two] using hdiag

end DOZZ.Proofs
