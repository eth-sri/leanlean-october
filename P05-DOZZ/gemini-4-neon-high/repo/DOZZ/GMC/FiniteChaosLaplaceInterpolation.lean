/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.FiniteChaosTwoBlockIBP
public import DOZZ.GMC.FiniteChaosInterpolationExpectation
public import DOZZ.GMC.FiniteGaussianInterpolationIdentity
public import DOZZ.GMC.FiniteChaosLaplaceLinearChain

/-! Laplace-test interpolation for finite Gaussian vectors represented on standard coordinates. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace DOZZ.Proofs

/-- The row Gram covariance of a square standard-Gaussian linear image. -/
noncomputable def finiteChaosMatrixRowCovariance {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i j : Fin (n + 1)) : ℝ := ∑ k, A i k * A j k

/-- The diagonal variance vector of a standard-Gaussian linear image. -/
noncomputable def finiteChaosMatrixRowVariance {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Fin (n + 1) → ℝ :=
  fun i => finiteChaosMatrixRowCovariance A i i

/-- The field along the independent two-block Gaussian interpolation. -/
noncomputable def finiteChaosMatrixTwoBlockField {n : ℕ}
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (t : ℝ)
    (x y : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i => Real.sqrt t * finiteChaosLinearImageVector A x i +
    Real.sqrt (1 - t) * finiteChaosLinearImageVector B y i

/-- The linearly interpolated Wick variance vector. -/
noncomputable def finiteChaosMatrixTwoBlockVariance {n : ℕ}
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (t : ℝ) : Fin (n + 1) → ℝ :=
  fun i => t * finiteChaosMatrixRowVariance A i +
    (1 - t) * finiteChaosMatrixRowVariance B i

/-- One Laplace-score coordinate on the matrix two-block interpolation. -/
noncomputable def finiteChaosMatrixLaplaceScore {n : ℕ}
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (a : Fin (n + 1) → ℝ) (γ s t : ℝ) (i : Fin (n + 1))
    (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) : ℝ :=
  finiteChaosVectorWeight a (finiteChaosMatrixTwoBlockVariance A B t) γ
      (finiteChaosMatrixTwoBlockField A B t z.1 z.2) i *
    (-s * Real.exp (-s * finiteChaosVectorMass a
      (finiteChaosMatrixTwoBlockVariance A B t) γ
      (finiteChaosMatrixTwoBlockField A B t z.1 z.2)))

/-- The pointwise derivative of the Laplace interpolation test expressed as its two Gaussian
linear coordinates and the changing Wick variance. -/
theorem kahaneInterpolatedLaplaceTestDerivative_eq_score_sum
    {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (a : Fin (n + 1) → ℝ) (γ s t : ℝ)
    (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :
    kahaneInterpolatedTestDerivative
        (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
        (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ
        (fun x => -s * Real.exp (-s * x)) t z =
    ∑ i, finiteChaosMatrixLaplaceScore A B a γ s t i z *
        (γ * (finiteChaosLinearImageVector A z.1 i / (2 * Real.sqrt t) -
          finiteChaosLinearImageVector B z.2 i / (2 * Real.sqrt (1 - t))) -
          γ ^ 2 / 2 * (finiteChaosMatrixRowVariance A i -
            finiteChaosMatrixRowVariance B i)) := by
  rw [kahaneInterpolatedTestDerivative, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [kahaneInterpolatedMass, finiteChaosMatrixLaplaceScore, finiteChaosVectorMass,
    finiteChaosVectorWeight, finiteChaosMatrixTwoBlockField, finiteChaosMatrixTwoBlockVariance,
    finiteChaosMatrixRowVariance, finiteChaosMatrixRowCovariance, finiteChaosLinearImageVector]
  ring

/-- The finite Laplace expectation along two standard-Gaussian linear images. -/
noncomputable def finiteChaosMatrixLaplaceInterpolationExpectation {n : ℕ}
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (a : Fin (n + 1) → ℝ) (γ s : ℝ) : ℝ → ℝ := fun t =>
  ∫ z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ),
    Real.exp (-s * kahaneInterpolatedMass
      (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
      (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ t z)
    ∂((standardGaussianFinMeasure n).prod (standardGaussianFinMeasure n))

/-- Under the local dominated-differentiation contract, the finite Laplace expectation has a
nonpositive derivative whenever the two covariance matrices are entrywise ordered. -/
theorem finiteChaosMatrixLaplaceInterpolationExpectation_deriv_nonpos
    {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (a : Fin (n + 1) → ℝ) (γ s t ε : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hs : 0 ≤ s) (ht : 0 < t) (ht1 : t < 1)
    (hcov : ∀ i j, finiteChaosMatrixRowCovariance A i j ≤
      finiteChaosMatrixRowCovariance B i j)
    (hε : 0 < ε) (hεleft : ε ≤ t) (hεright : ε ≤ 1 - t)
    (hMeas : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable
      (fun z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
        Real.exp (-s * kahaneInterpolatedMass
          (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
          (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ r z))
      ((standardGaussianFinMeasure n).prod (standardGaussianFinMeasure n)))
    (hInt : Integrable
      (fun z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
        Real.exp (-s * kahaneInterpolatedMass
          (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
          (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ t z))
      ((standardGaussianFinMeasure n).prod (standardGaussianFinMeasure n)))
    (hDMeas : AEStronglyMeasurable
      (fun z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
        kahaneInterpolatedTestDerivative
          (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
          (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ
          (fun x => -s * Real.exp (-s * x)) t z)
      ((standardGaussianFinMeasure n).prod (standardGaussianFinMeasure n)))
    (b : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ)
    (hb : Integrable b
      ((standardGaussianFinMeasure n).prod (standardGaussianFinMeasure n)))
    (hbound : ∀ᵐ z ∂((standardGaussianFinMeasure n).prod (standardGaussianFinMeasure n)),
      ∀ r ∈ Metric.ball t ε,
        ‖kahaneInterpolatedTestDerivative
          (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
          (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ
          (fun x => -s * Real.exp (-s * x)) r z‖ ≤ b z) :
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
  refine ⟨kahaneInterpolatedExpectation_hasDerivAt
    (standardGaussianFinMeasure n) (standardGaussianFinMeasure n)
    (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
    (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ t ε
    (fun x => Real.exp (-s * x)) (fun x => -s * Real.exp (-s * x))
    (fun x => ((Real.hasDerivAt_exp (-s * x)).comp x
      (show HasDerivAt (fun u : ℝ => -s * u) (-s) x by simpa using (hasDerivAt_id x).const_mul (-s))).congr_deriv (by ring))
    hε hεleft hεright hMeas hInt hDMeas b hb hbound, ?_⟩
  let μ := standardGaussianFinMeasure n
  let ν := μ.prod μ
  let v := finiteChaosMatrixTwoBlockVariance A B t
  let V := finiteChaosMatrixTwoBlockField A B t
  let cY : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun y i => Real.sqrt (1 - t) * finiteChaosLinearImageVector B y i
  let cX : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun x i => Real.sqrt t * finiteChaosLinearImageVector A x i
  let S (i : Fin (n + 1)) (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :=
    finiteChaosMatrixLaplaceScore A B a γ s t i z
  let K (i j : Fin (n + 1)) (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :=
    finiteChaosVectorWeight a v γ (V z.1 z.2) i * finiteChaosVectorWeight a v γ (V z.1 z.2) j *
      (s ^ 2 * Real.exp (-s * finiteChaosVectorMass a v γ (V z.1 z.2)))
  let G (i j : Fin (n + 1)) (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :=
    γ * (if i = j then S i z else 0) + γ * K i j z
  have hfieldX (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :
      finiteChaosTwoBlockField A cY t z.1 z.2 = V z.1 z.2 :=
    funext fun i => by simp [finiteChaosTwoBlockField, V, cY, finiteChaosMatrixTwoBlockField, finiteChaosLinearImageVector]
  have hfieldY (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :
      finiteChaosTwoBlockField B cX (1 - t) z.2 z.1 = V z.1 z.2 :=
    funext fun i => by simp [finiteChaosTwoBlockField, V, cX, finiteChaosMatrixTwoBlockField, finiteChaosLinearImageVector]; ring
  have hscoreX i z : finiteChaosTwoBlockLaplaceScore A cY a v γ s t i z.1 z.2 = S i z := by
    dsimp [finiteChaosTwoBlockLaplaceScore, finiteChaosMatrixLaplaceScore, S, v]; rw [hfieldX z]
  have hscoreY i z : finiteChaosTwoBlockLaplaceScore B cX a v γ s (1 - t) i z.2 z.1 = S i z := by
    dsimp [finiteChaosTwoBlockLaplaceScore, finiteChaosMatrixLaplaceScore, S, v]; rw [hfieldY z]
  have hderivX i j z : finiteChaosTwoBlockLaplaceScoreDerivative A cY a v γ s t i j z.1 z.2 = G i j z := by
    dsimp [finiteChaosTwoBlockLaplaceScoreDerivative, finiteChaosTwoBlockLaplaceScore,
      finiteChaosMatrixLaplaceScore, S, K, G, v]; rw [hfieldX z]; ring
  have hderivY i j z : finiteChaosTwoBlockLaplaceScoreDerivative B cX a v γ s (1 - t) i j z.2 z.1 = G i j z := by
    dsimp [finiteChaosTwoBlockLaplaceScoreDerivative, finiteChaosTwoBlockLaplaceScore,
      finiteChaosMatrixLaplaceScore, S, K, G, v]; rw [hfieldY z]; ring
  have hX i : ∫ z, (∑ k, A i k * z.1 k) * S i z ∂ν =
      Real.sqrt t * ∑ j, finiteChaosMatrixRowCovariance A i j * ∫ z, G i j z ∂ν := by
    simpa only [hscoreX, hderivX, finiteChaosMatrixRowCovariance, μ, ν] using
      finiteChaos_laplace_X_block_ibp_on_product_first_of_measurable_shift
        A a v cY (by dsimp [cY]; fun_prop [finiteChaosLinearImageVector]) γ s t ha hs ht i
  have hY i : ∫ z, (∑ k, B i k * z.2 k) * S i z ∂ν =
      Real.sqrt (1 - t) * ∑ j, finiteChaosMatrixRowCovariance B i j * ∫ z, G i j z ∂ν := by
    simpa only [hscoreY, hderivY, finiteChaosMatrixRowCovariance, μ, ν] using
      finiteChaos_laplace_X_block_ibp_on_product_of_measurable_shift
        B a v cX (by dsimp [cX]; fun_prop [finiteChaosLinearImageVector]) γ s (1 - t) ha hs (by linarith) i
  have hSmeas i : Measurable (S i) := by
    dsimp [S, finiteChaosMatrixLaplaceScore]
    fun_prop [finiteChaosMatrixTwoBlockField, finiteChaosMatrixTwoBlockVariance,
      finiteChaosMatrixRowVariance, finiteChaosMatrixRowCovariance,
      finiteChaosLinearImageVector, finiteChaosVectorWeight, finiteChaosVectorMass]
  have hKmeas i j : Measurable (K i j) := by
    dsimp [K, V, v]
    fun_prop [finiteChaosMatrixTwoBlockField, finiteChaosMatrixTwoBlockVariance,
      finiteChaosMatrixRowVariance, finiteChaosMatrixRowCovariance,
      finiteChaosLinearImageVector, finiteChaosVectorWeight, finiteChaosVectorMass]
  have hSbound i z : ‖S i z‖ ≤ 1 := by
    simpa [S, finiteChaosMatrixLaplaceScore] using finiteChaos_laplace_first_weight_bound a v γ s ha hs (V z.1 z.2) i
  have hSInt i : Integrable (S i) ν := Integrable.of_bound (hSmeas i).aestronglyMeasurable 1 (ae_of_all ν (hSbound i))
  have hKInt i j : Integrable (K i j) ν := Integrable.of_bound (hKmeas i j).aestronglyMeasurable 4
    (ae_of_all ν fun z => by simpa [K] using finiteChaos_laplace_second_weight_bound a v γ s ha hs (V z.1 z.2) i j)
  have hcoord k : Integrable (fun x : Fin (n + 1) → ℝ => x k) μ := by
    simpa [μ, standardGaussianFinMeasure] using
      (integrable_eval IsGaussian.integrable_id :
        Integrable (fun x : Fin (n + 1) → ℝ => x k) (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1))
  have hArow i : Integrable (fun z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) => ∑ k, A i k * z.1 k) ν :=
    integrable_finsetSum Finset.univ fun k _ => (measurePreserving_fst.integrable_comp_of_integrable (hcoord k)).const_mul _
  have hBrow i : Integrable (fun z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) => ∑ k, B i k * z.2 k) ν :=
    integrable_finsetSum Finset.univ fun k _ => (measurePreserving_snd.integrable_comp_of_integrable (hcoord k)).const_mul _
  have hAScore i : Integrable (fun z => (∑ k, A i k * z.1 k) * S i z) ν :=
    (hArow i).norm.mono' ((hArow i).aestronglyMeasurable.mul (hSmeas i).aestronglyMeasurable)
      (ae_of_all ν fun z => by rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (hSbound i z) (norm_nonneg _)).trans_eq (mul_one _))
  have hBScore i : Integrable (fun z => (∑ k, B i k * z.2 k) * S i z) ν :=
    (hBrow i).norm.mono' ((hBrow i).aestronglyMeasurable.mul (hSmeas i).aestronglyMeasurable)
      (ae_of_all ν fun z => by rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (hSbound i z) (norm_nonneg _)).trans_eq (mul_one _))
  let AX i : ℝ := γ * ∫ z, (∑ k, A i k * z.1 k) * S i z ∂ν
  let BY i : ℝ := γ * ∫ z, (∑ k, B i k * z.2 k) * S i z ∂ν
  let H i j : ℝ := γ * ∫ z, G i j z ∂ν
  let Kbar i j : ℝ := ∫ z, K i j z ∂ν
  let Dbar i : ℝ := ∫ z, S i z ∂ν
  have hderivId : (∫ z, kahaneInterpolatedTestDerivative
      (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
      (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ
      (fun x => -s * Real.exp (-s * x)) t z ∂ν) =
      (∑ i, AX i) / (2 * Real.sqrt t) - (∑ i, BY i) / (2 * Real.sqrt (1 - t)) -
        γ ^ 2 / 2 * ∑ i, (finiteChaosMatrixRowVariance A i - finiteChaosMatrixRowVariance B i) * Dbar i := by
    let T i (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :=
      γ / (2 * Real.sqrt t) * ((∑ k, A i k * z.1 k) * S i z) -
        γ / (2 * Real.sqrt (1 - t)) * ((∑ k, B i k * z.2 k) * S i z) -
        γ ^ 2 / 2 * (finiteChaosMatrixRowVariance A i - finiteChaosMatrixRowVariance B i) * S i z
    have hpt z : kahaneInterpolatedTestDerivative
        (finiteChaosLinearImageVector A) (finiteChaosLinearImageVector B)
        (finiteChaosMatrixRowVariance A) (finiteChaosMatrixRowVariance B) a γ
        (fun x => -s * Real.exp (-s * x)) t z = ∑ i, T i z := by
      rw [kahaneInterpolatedLaplaceTestDerivative_eq_score_sum]
      refine Finset.sum_congr rfl fun i _ => ?_; dsimp [T, S, finiteChaosLinearImageVector]; ring
    have h1 i : Integrable (fun z => γ / (2 * Real.sqrt t) * ((∑ k, A i k * z.1 k) * S i z)) ν := (hAScore i).const_mul _
    have h2 i : Integrable (fun z => γ / (2 * Real.sqrt (1 - t)) * ((∑ k, B i k * z.2 k) * S i z)) ν := (hBScore i).const_mul _
    have h12 i : Integrable (fun z => γ / (2 * Real.sqrt t) * ((∑ k, A i k * z.1 k) * S i z) -
        γ / (2 * Real.sqrt (1 - t)) * ((∑ k, B i k * z.2 k) * S i z)) ν := (h1 i).sub (h2 i)
    have h3 i : Integrable (fun z => γ ^ 2 / 2 * (finiteChaosMatrixRowVariance A i - finiteChaosMatrixRowVariance B i) * S i z) ν :=
      (hSInt i).const_mul _
    have hTint i : Integrable (T i) ν := (h12 i).sub (h3 i)
    rw [integral_congr_ae (ae_of_all ν hpt), integral_finsetSum Finset.univ fun i _ => hTint i]
    have hev i : (∫ z, T i z ∂ν) = AX i / (2 * Real.sqrt t) - BY i / (2 * Real.sqrt (1 - t)) -
        γ ^ 2 / 2 * ((finiteChaosMatrixRowVariance A i - finiteChaosMatrixRowVariance B i) * Dbar i) := by
      dsimp only [T, AX, BY, Dbar]
      rw [integral_sub (h12 i) (h3 i), integral_sub (h1 i) (h2 i),
        integral_const_mul, integral_const_mul, integral_const_mul]; ring
    simp_rw [hev, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  rw [show (∫ z, kahaneInterpolatedTestDerivative _ _ _ _ _ _ _ _ z ∂_) = _ from hderivId]
  exact kahaneInterpolation_derivative_nonpos_of_covariance_order
    γ t (finiteChaosMatrixRowCovariance A) (finiteChaosMatrixRowCovariance B)
    AX BY H Kbar Dbar ht ht1 hcov
    (fun i j => integral_nonneg fun z => mul_nonneg (mul_nonneg (mul_nonneg (ha i) (Real.exp_nonneg _))
      (mul_nonneg (ha j) (Real.exp_nonneg _))) (mul_nonneg (sq_nonneg s) (Real.exp_nonneg _)))
    (fun i => by
      dsimp only [AX, H]
      rw [hX i, ← mul_assoc, mul_comm γ, mul_assoc]; congr 1
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring)
    (fun i => by
      dsimp only [BY, H]
      rw [hY i, ← mul_assoc, mul_comm γ, mul_assoc]; congr 1
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring)
    (fun i j => by
      dsimp only [H, Kbar, Dbar]
      rw [← integral_const_mul]
      by_cases hij : i = j
      · subst hij
        rw [integral_congr_ae (ae_of_all ν fun z => show γ * G i i z = γ ^ 2 * S i z + γ ^ 2 * K i i z by
            dsimp [G]; simp; ring),
          integral_add ((hSInt i).const_mul _) ((hKInt i i).const_mul _),
          integral_const_mul, integral_const_mul]; simp; ring
      · rw [integral_congr_ae (ae_of_all ν fun z => show γ * G i j z = γ ^ 2 * K i j z by
            dsimp [G]; simp [hij]; ring),
          integral_const_mul]; simp [hij])

end DOZZ.Proofs
