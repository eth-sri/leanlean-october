/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.FiniteChaosTestGrowth
public import DOZZ.GMC.FiniteChaosLaplaceBounds
public import DOZZ.GMC.FiniteChaosSmoothKahane
public import DOZZ.GMC.FiniteChaosInterpolationExpectation
public import DOZZ.GMC.FiniteGaussianInterpolationIdentity
public import DOZZ.GMC.FiniteGaussianProduct
public import DOZZ.GMC.FiniteGaussianIntegrationByPartsGrowth
public import DOZZ.GMC.FiniteGaussianTilt

/-! Smooth-test Kahane interpolation for finite Gaussian chaos sums. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Distributions Topology

namespace DOZZ.Proofs

private lemma gaussianCovariance_prod_comp
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    (μ : Measure Ω) (P' : Measure Ω') (W : Ω' → ι → ℝ)
    (hW : IsCenteredJointlyGaussian P' W) {φ : Ω → Ω'} (hφ : MeasurePreserving φ μ P') (i j : ι) :
    DOZZ.gaussianCovariance μ (fun ω => W (φ ω) i) (fun ω => W (φ ω) j) =
      DOZZ.gaussianCovariance P' (fun ω => W ω i) (fun ω => W ω j) := by
  classical
  have hmem : ∀ l, MemLp (fun ω => W ω l) 2 P' := fun l => by
    simpa [Pi.single_apply] using (hW.2.2 (Pi.single l 1)).1
  have hint : Integrable (fun ω => W ω i * W ω j) P' :=
    memLp_one_iff_integrable.1 ((hmem i).mul (hmem j) (hpqr := ⟨by simpa using ENNReal.inv_two_add_inv_two⟩))
  have hmap := integral_map hφ.aemeasurable (hφ.map_eq.symm ▸ hint).aestronglyMeasurable
  rw [hφ.map_eq] at hmap; simpa [DOZZ.gaussianCovariance] using hmap.symm

/-- The smooth Kahane interpolation derivative has nonpositive expectation. The stated
integrability conditions are the finite exponential-envelope consequences needed by Gaussian IBP
and by rearranging the finite sums. -/
theorem kahaneSmoothInterpolation_integrand_nonpos_of_gaussian_ibp
    {ΩX ΩY ι : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]
    [Fintype ι] [DecidableEq ι]
    (PX : Measure ΩX) (PY : Measure ΩY)
    (X : ΩX → ι → ℝ) (Y : ΩY → ι → ℝ)
    (hX : IsCenteredJointlyGaussian PX X) (hY : IsCenteredJointlyGaussian PY Y)
    (a vX vY : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (γ t : ℝ)
    (F' F'' : ℝ → ℝ)
    (hF'meas : Measurable F') (hF''meas : Measurable F'')
    (hF' : ∀ x, HasDerivAt F' (F'' x) x)
    (hF''nonneg : ∀ x, 0 ≤ x → 0 ≤ F'' x)
    (ht : 0 < t) (ht1 : t < 1)
    (hvX : ∀ i, vX i = DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω i))
    (hvY : ∀ i, vY i = DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω i))
    (hcov : ∀ i j,
      DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω j) ≤
        DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω j))
    (c : Sum ι ι → ℝ) (hc : ∀ k, 0 ≤ c k) (M : ℝ) (hM : 0 ≤ M)
    (hGbound : ∀ z i,
      ‖kahaneSumVectorScore a (fun i => t * vX i + (1 - t) * vY i)
          γ t F' z i‖ ≤ M * Real.exp (∑ k, c k * |z k|))
    (hDbound : ∀ z i k,
      ‖kahaneSumVectorScoreDerivative a (fun i => t * vX i + (1 - t) * vY i)
          γ t F' F'' z i k‖ ≤ M * Real.exp (∑ k, c k * |z k|))
    (hScoreInt : ∀ i, Integrable
      (fun ω : ΩX × ΩY => kahaneSumVectorScore a (fun i => t * vX i + (1 - t) * vY i)
        γ t F' (fun k => match k with
          | Sum.inl j => X ω.1 j
          | Sum.inr j => Y ω.2 j) i) (PX.prod PY))
    (hXScoreInt : ∀ i, Integrable
      (fun ω : ΩX × ΩY => X ω.1 i * kahaneSumVectorScore a
        (fun i => t * vX i + (1 - t) * vY i) γ t F'
        (fun k => match k with
          | Sum.inl j => X ω.1 j
          | Sum.inr j => Y ω.2 j) i) (PX.prod PY))
    (hYScoreInt : ∀ i, Integrable
      (fun ω : ΩX × ΩY => Y ω.2 i * kahaneSumVectorScore a
        (fun i => t * vX i + (1 - t) * vY i) γ t F'
        (fun k => match k with
          | Sum.inl j => X ω.1 j
          | Sum.inr j => Y ω.2 j) i) (PX.prod PY))
    (_hFieldDInt : ∀ i j, Integrable
      (fun ω : ΩX × ΩY => kahaneSumVectorFieldScoreDerivative a
        (fun i => t * vX i + (1 - t) * vY i) γ t F' F''
        (fun k => match k with
          | Sum.inl l => X ω.1 l
          | Sum.inr l => Y ω.2 l) i j) (PX.prod PY))
    (hKInt : ∀ i j, Integrable
      (fun ω : ΩX × ΩY => finiteChaosVectorWeight a (fun i => t * vX i + (1 - t) * vY i)
        γ (kahaneSumVectorField t (fun k => match k with
          | Sum.inl l => X ω.1 l
          | Sum.inr l => Y ω.2 l)) i *
        finiteChaosVectorWeight a (fun i => t * vX i + (1 - t) * vY i)
          γ (kahaneSumVectorField t (fun k => match k with
            | Sum.inl l => X ω.1 l
            | Sum.inr l => Y ω.2 l)) j *
        F'' (finiteChaosVectorMass a (fun i => t * vX i + (1 - t) * vY i) γ
          (kahaneSumVectorField t (fun k => match k with
            | Sum.inl l => X ω.1 l
            | Sum.inr l => Y ω.2 l)))) (PX.prod PY)) :
    ∫ ω, kahaneInterpolatedTestDerivative X Y vX vY a γ F' t ω ∂(PX.prod PY) ≤ 0 := by
  classical
  let _ : IsProbabilityMeasure PX := hX.1
  let _ : IsProbabilityMeasure PY := hY.1
  let μ : Measure (ΩX × ΩY) := PX.prod PY
  let v : ι → ℝ := fun i => t * vX i + (1 - t) * vY i
  let Z : ΩX × ΩY → Sum ι ι → ℝ := fun ω k => match k with | .inl i => X ω.1 i | .inr i => Y ω.2 i
  let score (ω : ΩX × ΩY) (i : ι) := kahaneSumVectorScore a v γ t F' (Z ω) i
  let fieldD (ω : ΩX × ΩY) (i j : ι) := kahaneSumVectorFieldScoreDerivative a v γ t F' F'' (Z ω) i j
  let K (ω : ΩX × ΩY) (i j : ι) :=
    finiteChaosVectorWeight a v γ (kahaneSumVectorField t (Z ω)) i *
      finiteChaosVectorWeight a v γ (kahaneSumVectorField t (Z ω)) j *
        F'' (finiteChaosVectorMass a v γ (kahaneSumVectorField t (Z ω)))
  let Hbar (i j : ι) := γ * ∫ ω, fieldD ω i j ∂μ
  let Kbar (i j : ι) := ∫ ω, K ω i j ∂μ
  let Dbar (i : ι) := ∫ ω, score ω i ∂μ
  let A (i : ι) := γ * ∫ ω, X ω.1 i * score ω i ∂μ
  let B (i : ι) := γ * ∫ ω, Y ω.2 i * score ω i ∂μ
  -- Block-diagonal covariance of the concatenated independent Gaussian vector Z
  have hcross : ∀ i j, DOZZ.gaussianCovariance μ (fun ω => X ω.1 i) (fun ω => Y ω.2 j) = 0 := fun i j => by
    rw [DOZZ.gaussianCovariance, integral_prod_mul (fun x => X x i) (fun y => Y y j),
      coord_mean PX X hX i, coord_mean PY Y hY j, zero_mul]
  have hZcov : ∀ k l, DOZZ.gaussianCovariance μ (fun ω => Z ω k) (fun ω => Z ω l) =
      match k, l with
      | .inl i, .inl j => DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω j)
      | .inr i, .inr j => DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω j)
      | _, _ => 0 := fun k l => by
    cases k with
    | inl i => cases l with
      | inl j => exact gaussianCovariance_prod_comp μ PX X hX measurePreserving_fst i j
      | inr j => exact hcross i j
    | inr i => cases l with
      | inl j => simpa [DOZZ.gaussianCovariance, mul_comm] using hcross j i
      | inr j => exact gaussianCovariance_prod_comp μ PY Y hY measurePreserving_snd i j
  -- Gaussian IBP for any coordinate k of Z
  have hZ := independent_product_concat_isCenteredJointlyGaussian PX PY X Y hX hY
  have hIBP : ∀ (i : ι) (k : Sum ι ι),
      (∫ ω, Z ω k * score ω i ∂μ) =
        ∑ l, DOZZ.gaussianCovariance μ (fun ω => Z ω k) (fun ω => Z ω l) *
          ∫ ω, kahaneSumVectorScoreDerivative a v γ t F' F'' (Z ω) i l ∂μ := fun i k => by
    have hGm : Measurable (fun z => kahaneSumVectorScore a v γ t F' z i) := by
      dsimp [kahaneSumVectorScore, finiteChaosVectorTestScore]
      fun_prop [kahaneSumVectorField, finiteChaosVectorMass, finiteChaosVectorWeight]
    have hDm : ∀ l, Measurable (fun z => kahaneSumVectorScoreDerivative a v γ t F' F'' z i l) := fun l => by
      cases l with
      | inl j =>
        by_cases hij : i = j <;>
          · simp [kahaneSumVectorScoreDerivative, kahaneSumVectorFieldScoreDerivative,
              finiteChaosVectorTestScoreDerivative, hij]
            fun_prop [kahaneSumVectorField, finiteChaosVectorMass, finiteChaosVectorWeight]
      | inr j =>
        by_cases hij : i = j <;>
          · simp [kahaneSumVectorScoreDerivative, kahaneSumVectorFieldScoreDerivative,
              finiteChaosVectorTestScoreDerivative, hij]
            fun_prop [kahaneSumVectorField, finiteChaosVectorMass, finiteChaosVectorWeight]
    exact finite_gaussian_integration_by_parts_of_absExp_bound μ Z hZ k _ _ hGm hDm c hc M hM
      (fun z => hGbound z i) (fun z l => hDbound z i l)
      (fun x d s => kahaneSumVectorScore_directional_hasDerivAt a v γ t F' F'' hF' x d i s)
  have hXibp : ∀ i, A i = Real.sqrt t * ∑ j,
      DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω j) * Hbar i j := fun i => by
    dsimp only [A, Hbar]
    rw [show (∫ ω, X ω.1 i * score ω i ∂μ) = ∫ ω, Z ω (.inl i) * score ω i ∂μ from rfl,
      hIBP i (.inl i), Fintype.sum_sum_type]
    have h0 : ∑ j, DOZZ.gaussianCovariance μ (fun ω => Z ω (.inl i)) (fun ω => Z ω (.inr j)) *
        ∫ ω, kahaneSumVectorScoreDerivative a v γ t F' F'' (Z ω) i (.inr j) ∂μ = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hZcov (.inl i) (.inr j), zero_mul]
    rw [h0, add_zero, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hZcov (.inl i) (.inl j)]
    simp only [fieldD, kahaneSumVectorScoreDerivative, integral_const_mul]; ring
  have hYibp : ∀ i, B i = Real.sqrt (1 - t) * ∑ j,
      DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω j) * Hbar i j := fun i => by
    dsimp only [B, Hbar]
    rw [show (∫ ω, Y ω.2 i * score ω i ∂μ) = ∫ ω, Z ω (.inr i) * score ω i ∂μ from rfl,
      hIBP i (.inr i), Fintype.sum_sum_type]
    have h0 : ∑ j, DOZZ.gaussianCovariance μ (fun ω => Z ω (.inr i)) (fun ω => Z ω (.inl j)) *
        ∫ ω, kahaneSumVectorScoreDerivative a v γ t F' F'' (Z ω) i (.inl j) ∂μ = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hZcov (.inr i) (.inl j), zero_mul]
    rw [h0, zero_add, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hZcov (.inr i) (.inr j)]
    simp only [fieldD, kahaneSumVectorScoreDerivative, integral_const_mul]; ring
  have hHessian : ∀ i j, Hbar i j = γ ^ 2 * Kbar i j + if i = j then γ ^ 2 * Dbar i else 0 := fun i j => by
    dsimp only [Hbar, Kbar, Dbar]
    rw [← integral_const_mul]
    have hpt : ∀ ω, γ * fieldD ω i j = γ ^ 2 * K ω i j + if i = j then γ ^ 2 * score ω i else 0 := fun ω => by
      simp only [fieldD, kahaneSumVectorFieldScoreDerivative, finiteChaosVectorTestScoreDerivative]
      by_cases hij : i = j
      · subst hij; dsimp [score, K, kahaneSumVectorScore, finiteChaosVectorTestScore]; simp; ring
      · simp only [ite_eq_right hij]; dsimp [K]; ring
    rw [integral_congr_ae (ae_of_all μ hpt)]
    by_cases hij : i = j
    · subst hij; simp only [ite_true]
      rw [integral_add ((hKInt i i).const_mul _) ((hScoreInt i).const_mul _),
        integral_const_mul, integral_const_mul]
    · simp only [ite_eq_right hij, add_zero, integral_const_mul]
  have hKnonneg : ∀ i j, 0 ≤ Kbar i j := fun i j => integral_nonneg fun ω =>
    mul_nonneg (mul_nonneg (mul_nonneg (ha i) (Real.exp_nonneg _)) (mul_nonneg (ha j) (Real.exp_nonneg _)))
      (hF''nonneg _ (finiteChaosVectorMass_nonneg a v γ ha _))
  -- Identify the expected interpolation derivative
  have hderivId : ∫ ω, kahaneInterpolatedTestDerivative X Y vX vY a γ F' t ω ∂μ =
      (∑ i, A i) / (2 * Real.sqrt t) - (∑ i, B i) / (2 * Real.sqrt (1 - t)) -
      γ ^ 2 / 2 * ∑ i, (vX i - vY i) * Dbar i := by
    have hpt : ∀ ω, kahaneInterpolatedTestDerivative X Y vX vY a γ F' t ω =
        ∑ i, ((γ / (2 * Real.sqrt t)) * (X ω.1 i * score ω i) -
          (γ / (2 * Real.sqrt (1 - t))) * (Y ω.2 i * score ω i) -
          (γ ^ 2 / 2 * (vX i - vY i)) * score ω i) := fun ω => by
      rw [kahaneInterpolatedTestDerivative,
        show kahaneInterpolatedMass X Y vX vY a γ t ω = finiteChaosVectorMass a v γ (kahaneSumVectorField t (Z ω)) by
          simp [kahaneInterpolatedMass, finiteChaosVectorMass, finiteChaosVectorWeight,
            kahaneSumVectorField, Z, v, mul_comm], Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [score, kahaneSumVectorScore, finiteChaosVectorTestScore,
        finiteChaosVectorWeight, kahaneSumVectorField, Z, v]; ring
    have hint_i : ∀ i, Integrable (fun ω => (γ / (2 * Real.sqrt t)) * (X ω.1 i * score ω i) -
        (γ / (2 * Real.sqrt (1 - t))) * (Y ω.2 i * score ω i) -
        (γ ^ 2 / 2 * (vX i - vY i)) * score ω i) μ := fun i =>
      (((hXScoreInt i).const_mul _).sub ((hYScoreInt i).const_mul _)).sub ((hScoreInt i).const_mul _)
    rw [integral_congr_ae (ae_of_all μ hpt), integral_finsetSum Finset.univ fun i _ => hint_i i]
    have hev : ∀ i, (∫ ω, ((γ / (2 * Real.sqrt t)) * (X ω.1 i * score ω i) -
        (γ / (2 * Real.sqrt (1 - t))) * (Y ω.2 i * score ω i) -
        (γ ^ 2 / 2 * (vX i - vY i)) * score ω i) ∂μ) =
        A i / (2 * Real.sqrt t) - B i / (2 * Real.sqrt (1 - t)) - γ ^ 2 / 2 * ((vX i - vY i) * Dbar i) := fun i => by
      have h1 : Integrable (fun ω => (γ / (2 * Real.sqrt t)) * (X ω.1 i * score ω i)) μ := (hXScoreInt i).const_mul _
      have h2 : Integrable (fun ω => (γ / (2 * Real.sqrt (1 - t))) * (Y ω.2 i * score ω i)) μ := (hYScoreInt i).const_mul _
      have h12 : Integrable (fun ω => (γ / (2 * Real.sqrt t)) * (X ω.1 i * score ω i) -
          (γ / (2 * Real.sqrt (1 - t))) * (Y ω.2 i * score ω i)) μ := h1.sub h2
      have h3 : Integrable (fun ω => (γ ^ 2 / 2 * (vX i - vY i)) * score ω i) μ := (hScoreInt i).const_mul _
      rw [integral_sub h12 h3, integral_sub h1 h2,
        integral_const_mul, integral_const_mul, integral_const_mul]
      dsimp only [A, B, Dbar]; ring
    simp_rw [hev, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  rw [hderivId]
  have hsign := kahaneInterpolation_derivative_nonpos_of_covariance_order γ t
    (fun i j => DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω j))
    (fun i j => DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω j))
    A B Hbar Kbar Dbar ht ht1 hcov hKnonneg hXibp hYibp hHessian
  simpa only [show (∑ i, (vX i - vY i) * Dbar i) = ∑ i, (DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω i) -
    DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω i)) * Dbar i from
    Finset.sum_congr rfl fun i _ => by rw [hvX i, hvY i]] using hsign

end DOZZ.Proofs
