module

public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
public import DOZZ.GMC.FiniteChaosLaplaceBounds
public import DOZZ.GMC.FiniteChaosSmoothKahane
public import DOZZ.GMC.FiniteChaosTestIntegrationByParts
public import DOZZ.GMC.KahaneAffineSoftMaxBounds
public import DOZZ.GMC.FiniteGaussianProduct
public import DOZZ.GMC.FiniteGaussianIntegrationByPartsGrowth
public import DOZZ.GMC.FiniteGaussianTilt
public import DOZZ.GMC.Moments.GaussianFDD
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.GMC.FiniteGaussianExponentialIntegrability
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.Lattice
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Distributions ENNReal NNReal

namespace DOZZ.Proofs

variable {ΩX ΩY ι : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY] [Fintype ι] {PX : Measure ΩX}
  {PY : Measure ΩY} {X : ΩX → ι → ℝ} {Y : ΩY → ι → ℝ} (a : ι → ℝ) {F' : ℝ → ℝ} {F'' : ℝ → ℝ}
  (hF'meas : Measurable F') {t : ℝ} (γ : ℝ) (hF''meas : Measurable F'') {M : ℝ} (hM : 0 ≤ M)
  (i : ι)

/-- Cross covariance of independent coordinates on a product space is zero for centered
Gaussian families. -/
theorem gaussianCovariance_product_cross_eq_zero [DecidableEq ι] (hX : IsCenteredJointlyGaussian PX X) (hY : IsCenteredJointlyGaussian PY Y) (j : ι) :
    DOZZ.gaussianCovariance (PX.prod PY)
        (fun ω => X ω.1 i) (fun ω => Y ω.2 j) = 0 := by
  let  := hX.1
  let  := hY.1
  rw [DOZZ.gaussianCovariance, show  ∫ ω , X ω.1 i * Y ω.2 j ∂PX.prod PY  =
      (∫ x, X x i ∂PX) * ∫ y, Y y j ∂PY by grind [integral_prod_mul], coord_mean hX i, coord_mean hY j]
  simp

/-- The covariance of the concatenation of independent centered Gaussian vectors on a product
space is block diagonal. -/
theorem gaussianCovariance_product_concat [DecidableEq ι] (hX : IsCenteredJointlyGaussian PX X) (hY : IsCenteredJointlyGaussian PY Y) (i j : Sum ι ι) :
    DOZZ.gaussianCovariance (PX.prod PY)
        (fun ω => match i with | Sum.inl k => X ω.1 k | Sum.inr k => Y ω.2 k)
        (fun ω => match j with | Sum.inl k => X ω.1 k | Sum.inr k => Y ω.2 k) =
      match i, j with
      | Sum.inl k, Sum.inl l =>
          DOZZ.gaussianCovariance PX (fun ω => X ω k) (fun ω => X ω l)
      | Sum.inr k, Sum.inr l =>
          DOZZ.gaussianCovariance PY (fun ω => Y ω k) (fun ω => Y ω l)
      | _, _ => 0 := by
  cases i with
  | inl i =>
      cases j with
      | inl j =>
          classical
          let  := hY.1
          let μ  := PX.prod PY
          let hfst : MeasurePreserving Prod.fst μ PX := measurePreserving_fst
          have hHolder : ENNReal.HolderTriple 2 2 1 := ⟨by
            simpa using ENNReal.inv_two_add_inv_two⟩
          have hprodMem := (show MemLp _ 2 PX by
              obtain ⟨hm, _⟩ := hX.2.2 (Pi.single i 1)
              simpa [Pi.single_apply] using hm).mul (by
              obtain ⟨hm, _⟩ := hX.2.2 (Pi.single j 1)
              simpa [Pi.single_apply] using hm) (hpqr := hHolder)
          have hprodInt  :=
            memLp_one_iff_integrable.mp (by assumption)
          have hmap := integral_map hfst.aemeasurable (show Integrable (fun x => X .. * X ..) _ by
              rw [hfst.map_eq]
              assumption).aestronglyMeasurable
          rw [hfst.map_eq] at hmap
          exact hmap.symm
      | inr j =>
          exact gaussianCovariance_product_cross_eq_zero i hX hY j
  | inr i =>
      cases j with
      | inl j =>
          simpa [DOZZ.gaussianCovariance, mul_comm] using
           gaussianCovariance_product_cross_eq_zero j hX hY i 
      | inr j =>
          classical
          let  := hX.1
          let  := hY.1
          let μ  := PX.prod PY
          let hsnd : MeasurePreserving Prod.snd μ PY := measurePreserving_snd
          have hHolder : ENNReal.HolderTriple 2 2 1 := ⟨by
            simpa using ENNReal.inv_two_add_inv_two⟩
          have hprodMem := (show MemLp _ 2 PY by
              obtain ⟨hm, _⟩ := hY.2.2 (Pi.single i 1)
              simpa [Pi.single_apply] using hm).mul (by
              obtain ⟨hm, _⟩ := hY.2.2 (Pi.single j 1)
              simpa [Pi.single_apply] using hm) (hpqr := hHolder)
          have hprodInt  :=
            memLp_one_iff_integrable.mp (by assumption)
          have hmap := integral_map hsnd.aemeasurable (show Integrable (fun y => Y .. * Y ..) _ by
              rw [hsnd.map_eq]
              assumption).aestronglyMeasurable
          rw [hsnd.map_eq] at hmap
          exact hmap.symm

include hF'meas hF''meas hM

/-- Gaussian integration by parts for a smooth Kahane score on the concatenated independent
blocks. This is the reusable Stein step in the finite interpolation argument. -/
theorem kahaneSumVectorScore_gaussian_integration_by_parts [DecidableEq ι] (hX : IsCenteredJointlyGaussian PX X) (hY : IsCenteredJointlyGaussian PY Y) {v : ι → ℝ} (hF' : ∀ x, HasDerivAt F' (F'' x) x) {c : Sum ι ι → ℝ} (hc : ∀ k, 0 ≤ c k) (hGbound : ∀ z i,
      ‖kahaneSumVectorScore a v γ t F' z i‖ ≤
        M * Real.exp (∑ k, c k * |z k|)) (hDbound : ∀ z i k,
      ‖kahaneSumVectorScoreDerivative a v γ t F' F'' z i k‖ ≤
        M * Real.exp (∑ k, c k * |z k|)) {k : Sum ι ι} :
    ∫ ω, (fun ω : ΩX × ΩY =>
        match k with
        | Sum.inl j => X ω.1 j
        | Sum.inr j => Y ω.2 j) ω *
        kahaneSumVectorScore a v γ t F'
          (fun j => match j with
            | Sum.inl l => X ω.1 l
            | Sum.inr l => Y ω.2 l) i ∂(PX.prod PY) =
      ∑ j, DOZZ.gaussianCovariance (PX.prod PY)
          (fun ω => match k with
            | Sum.inl l => X ω.1 l
            | Sum.inr l => Y ω.2 l)
          (fun ω => match j with
            | Sum.inl l => X ω.1 l
            | Sum.inr l => Y ω.2 l) *
        ∫ ω, kahaneSumVectorScoreDerivative a v γ t F' F''
          (fun j => match j with
            | Sum.inl l => X ω.1 l
            | Sum.inr l => Y ω.2 l) i j ∂(PX.prod PY) := by
  classical
  let D : (Sum .. → ℝ) → Sum .. → ℝ := fun z =>
    kahaneSumVectorScoreDerivative a v γ t F' F'' z i
  exact finite_gaussian_integration_by_parts_of_absExp_bound (independent_product_concat_isCenteredJointlyGaussian hX hY) k D (fun z => kahaneSumVectorScore a v γ t F' z i) (by
fun_prop [kahaneSumVectorScore, finiteChaosVectorTestScore, kahaneSumVectorField, finiteChaosVectorMass, finiteChaosVectorWeight]) (by
intro j
cases j with
| inl j =>
by_cases hij : i = j
· simp [D, kahaneSumVectorScoreDerivative,
    kahaneSumVectorFieldScoreDerivative, finiteChaosVectorTestScoreDerivative,
    hij]
  fun_prop [kahaneSumVectorField, finiteChaosVectorMass, finiteChaosVectorWeight]
· simp [D, kahaneSumVectorScoreDerivative,
    kahaneSumVectorFieldScoreDerivative, finiteChaosVectorTestScoreDerivative,
    hij]
  fun_prop [kahaneSumVectorField, finiteChaosVectorMass, finiteChaosVectorWeight]
| inr j =>
by_cases hij : i = j
· simp [D, kahaneSumVectorScoreDerivative,
    kahaneSumVectorFieldScoreDerivative, finiteChaosVectorTestScoreDerivative,
    hij]
  fun_prop [kahaneSumVectorField, finiteChaosVectorMass, finiteChaosVectorWeight]
· simp [D, kahaneSumVectorScoreDerivative,
    kahaneSumVectorFieldScoreDerivative, finiteChaosVectorTestScoreDerivative,
    hij]
  fun_prop [kahaneSumVectorField, finiteChaosVectorMass, finiteChaosVectorWeight]) hc hM (by grind) (by grind) fun x d s => kahaneSumVectorScore_directional_hasDerivAt hF'

/-- The smooth Kahane interpolation derivative has nonpositive expectation. The stated
integrability conditions are the finite exponential-envelope consequences needed by Gaussian IBP
and by rearranging the finite sums. -/
theorem kahaneSmoothInterpolation_integrand_nonpos_of_gaussian_ibp [DecidableEq ι] (hX : IsCenteredJointlyGaussian PX X) (hY : IsCenteredJointlyGaussian PY Y) {vX vY : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hF' : ∀ x, HasDerivAt F' (F'' x) x) (hF''nonneg : ∀ x, 0 ≤ x → 0 ≤ F'' x) (ht : 0 < t) (ht1 : t < 1) (hvX : ∀ i, vX i = DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω i)) (hvY : ∀ i, vY i = DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω i)) (hcov : ∀ i j,
      DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω j) ≤
        DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω j)) {c : Sum ι ι → ℝ} (hc : ∀ k, 0 ≤ c k) (hGbound : ∀ z i,
      ‖kahaneSumVectorScore a (fun i => t * vX i + (1 - t) * vY i)
          γ t F' z i‖ ≤ M * Real.exp (∑ k, c k * |z k|)) (hDbound : ∀ z i k,
      ‖kahaneSumVectorScoreDerivative a (fun i => t * vX i + (1 - t) * vY i)
          γ t F' F'' z i k‖ ≤ M * Real.exp (∑ k, c k * |z k|)) (hScoreInt : ∀ i, Integrable
      (fun ω : ΩX × ΩY => kahaneSumVectorScore a (fun i => t * vX i + (1 - t) * vY i)
        γ t F' (fun k => match k with
          | Sum.inl j => X ω.1 j
          | Sum.inr j => Y ω.2 j) i) (PX.prod PY)) (hXScoreInt : ∀ i, Integrable
      (fun ω : ΩX × ΩY => X ω.1 i * kahaneSumVectorScore a
        (fun i => t * vX i + (1 - t) * vY i) γ t F'
        (fun k => match k with
          | Sum.inl j => X ω.1 j
          | Sum.inr j => Y ω.2 j) i) (PX.prod PY)) (hYScoreInt : ∀ i, Integrable
      (fun ω : ΩX × ΩY => Y ω.2 i * kahaneSumVectorScore a
        (fun i => t * vX i + (1 - t) * vY i) γ t F'
        (fun k => match k with
          | Sum.inl j => X ω.1 j
          | Sum.inr j => Y ω.2 j) i) (PX.prod PY)) (hFieldDInt : ∀ i j, Integrable
      (fun ω : ΩX × ΩY => kahaneSumVectorFieldScoreDerivative a
        (fun i => t * vX i + (1 - t) * vY i) γ t F' F''
        (fun k => match k with
          | Sum.inl l => X ω.1 l
          | Sum.inr l => Y ω.2 l) i j) (PX.prod PY)) (hKInt : ∀ i j, Integrable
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
  let μ  := PX.prod PY
  let v : ι → ℝ := fun i => t * vX i + (1 - t) * vY i
  let Z : ΩX × ΩY → Sum ι ι → ℝ := fun ω k => match k with
    | Sum.inl i => X ω.1 i
    | Sum.inr i => Y ω.2 i
  let score ω i  :=
    kahaneSumVectorScore a v γ t F' (Z ω) i
  let fieldD ω i j  :=
    kahaneSumVectorFieldScoreDerivative a v γ t F' F'' (Z ω) i j
  let K ω i j  :=
    finiteChaosVectorWeight a v γ (kahaneSumVectorField t (Z ω)) i *
      finiteChaosVectorWeight a v γ (kahaneSumVectorField t (Z ω)) j *
        F'' (finiteChaosVectorMass a v γ (kahaneSumVectorField t (Z ω)))
  let Hbar : ι → ι → ℝ := fun i j => γ * ∫ ω, fieldD ω i j ∂μ
  let Kbar : ι → ι → ℝ := fun i j => ∫ ω, K ω i j ∂μ
  let Dbar : ι → ℝ := fun i => ∫ ω, score ω i ∂μ
  let A : ι → ℝ := fun i => γ * ∫ ω, X ω.1 i * score ω i ∂μ
  let B : ι → ℝ := fun i => γ * ∫ ω, Y ω.2 i * score ω i ∂μ
  rw [show ∫ ω, kahaneInterpolatedTestDerivative X Y vX vY a γ F' t ω ∂μ =
        (∑ i, A i) / (2 * Real.sqrt t) -
        (∑ i, B i) / (2 * Real.sqrt (1 - t)) -
        γ ^ 2 / 2 * ∑ i, (vX i - vY i) * Dbar i by
      have hpoint ω :
          kahaneInterpolatedTestDerivative X Y vX vY a γ F' t ω =
            ∑ i, score ω i * (γ * (X ω.1 i / (2 * Real.sqrt t) -
              Y ω.2 i / (2 * Real.sqrt (1 - t))) -
              γ ^ 2 / 2 * (vX i - vY i)) := by
        rw [kahaneInterpolatedTestDerivative]
        have hweight i :
            a i * Real.exp (γ * (Real.sqrt t * X ω.1 i +
              Real.sqrt (1 - t) * Y ω.2 i) -
              γ ^ 2 / 2 * (t * vX i + (1 - t) * vY i)) =
            finiteChaosVectorWeight a v γ (kahaneSumVectorField t (Z ω)) i := by
          rfl
        rw [show kahaneInterpolatedMass X Y vX vY a γ t ω =
            finiteChaosVectorMass a v γ (kahaneSumVectorField t (Z ω)) by
            rfl, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        simp only [score, kahaneSumVectorScore, finiteChaosVectorTestScore]
        grind
      have htermInt i : Integrable (fun ω : ΩX × ΩY =>
          score ω i * (γ * (X ω.1 i / (2 * Real.sqrt t) -
            Y ω.2 i / (2 * Real.sqrt (1 - t))) -
            γ ^ 2 / 2 * (vX i - vY i))) μ := by
        have hxy := ((hXScoreInt i).const_mul (γ / (2 * Real.sqrt t))).sub ((hYScoreInt i).const_mul (γ / (2 * Real.sqrt (1 - t))))
        convert hxy.sub ((hScoreInt i).const_mul (γ ^ 2 / 2 * (vX i - vY i))) using 1; ext ω; simp [score]; ring
      have htermEval i :
          (∫ ω, score ω i * (γ * (X ω.1 i / (2 * Real.sqrt t) -
            Y ω.2 i / (2 * Real.sqrt (1 - t))) -
            γ ^ 2 / 2 * (vX i - vY i)) ∂μ) =
          A i / (2 * Real.sqrt t) - B i / (2 * Real.sqrt (1 - t)) -
            γ ^ 2 / 2 * (vX i - vY i) * Dbar i := by
        have hpoint' ω :
            score ω i * (γ * (X ω.1 i / (2 * Real.sqrt t) -
              Y ω.2 i / (2 * Real.sqrt (1 - t))) -
              γ ^ 2 / 2 * (vX i - vY i)) =
            (γ / (2 * Real.sqrt t)) * (X ω.1 i * score ω i) -
              (γ / (2 * Real.sqrt (1 - t)) * (Y ω.2 i * score ω i)) -
              (γ ^ 2 / 2 * (vX i - vY i)) * score ω i := by
          ring
        calc
          _ = ∫ ω, (γ / (2 * Real.sqrt t)) * (X ω.1 i * score ω i) -
              (γ / (2 * Real.sqrt (1 - t)) * (Y ω.2 i * score ω i)) -
              (γ ^ 2 / 2 * (vX i - vY i)) * score ω i ∂μ := by
                apply integral_congr_ae
                exact ae_of_all μ hpoint'
          _ = (γ / (2 * Real.sqrt t)) * ∫ ω, X ω.1 i * score ω i ∂μ -
              (γ / (2 * Real.sqrt (1 - t)) * ∫ ω, Y ω.2 i * score ω i ∂μ) -
              (γ ^ 2 / 2 * (vX i - vY i)) * ∫ ω, score ω i ∂μ := by
                let hXi : Integrable (fun ω  =>
                    (γ / (2 * Real.sqrt t)) * (X ω.1 i * score ω i)) μ := by
                  fun_prop
                let hYi : Integrable (fun ω  =>
                    (γ / (2 * Real.sqrt (1 - t))) * (Y ω.2 i * score ω i)) μ := by
                  fun_prop
                calc
                  _ = (∫ ω, (γ / (2 * Real.sqrt t) * (X ω.1 i * score ω i) -
                        γ / (2 * Real.sqrt (1 - t)) * (Y ω.2 i * score ω i)) ∂μ) -
                      ∫ ω, (γ ^ 2 / 2 * (vX i - vY i)) * score ω i ∂μ := integral_sub (hXi.sub hYi) (by convert (hScoreInt i).const_mul (γ ^ 2 / 2 * (vX i - vY i)) using 1)
                  _ = _ := by
                    simp [integral_sub hXi hYi, integral_const_mul]
          _ = _ := by ring
      exact (Eq.trans (by
  apply integral_congr_ae
  exact ae_of_all μ hpoint) (integral_finsetSum Finset.univ fun i hi => htermInt i)).trans (by
              calc
                _ = ∑ i, (A i / (2 * Real.sqrt t) - B i / (2 * Real.sqrt (1 - t)) -
                    γ ^ 2 / 2 * (vX i - vY i) * Dbar i) := by
                      apply Finset.sum_congr rfl
                      intro i hi
                      exact htermEval i
                _ = (∑ i, A i) / (2 * Real.sqrt t) -
                    (∑ i, B i) / (2 * Real.sqrt (1 - t)) -
                    γ ^ 2 / 2 * ∑ i, (vX i - vY i) * Dbar i := by
                      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
                        ← Finset.sum_div, ← Finset.sum_div]
                      congr 1
                      grind [Finset.mul_sum])]
  have hsign := kahaneInterpolation_derivative_nonpos_of_covariance_order (t := t) (covX := fun i j => DOZZ.gaussianCovariance PX (fun ω => X ω i) fun ω => X ω j) (covY := fun i j => DOZZ.gaussianCovariance PY (fun ω => Y ω i) fun ω => Y ω j) γ A B Hbar Kbar Dbar ht ht1 hcov (by
      intro i j
      apply integral_nonneg
      intro ω
      exact mul_nonneg (mul_nonneg (mul_nonneg (ha i) (Real.exp_nonneg _)) (mul_nonneg (ha j) (Real.exp_nonneg _)))
        (hF''nonneg _ (finiteChaosVectorMass_nonneg (a := a) v γ (kahaneSumVectorField t (Z ω)) ha) )) (by
      intro i
      have hIBP := kahaneSumVectorScore_gaussian_integration_by_parts (PX := PX) (PY := PY) (X := X) (Y := Y) (v := v) (t := t) (F' := F') (F'' := F'') (c := c) (M := M) (k := Sum.inl i) a hF'meas γ hF''meas hM i hX hY hF' hc hGbound hDbound
      calc
        A i = γ * (∑ k, DOZZ.gaussianCovariance μ
            (fun ω => Z ω (Sum.inl i)) (fun ω => Z ω k) *
            ∫ ω, kahaneSumVectorScoreDerivative a v γ t F' F'' (Z ω) i k ∂μ) := rfl.trans (by grind)
        _ = Real.sqrt t * ∑ j,
            DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω j) * Hbar i j := by
              rw [show (∑ k, DOZZ.gaussianCovariance μ
          (fun ω => Z ω (Sum.inl i)) (fun ω => Z ω k) *
            ∫ ω, kahaneSumVectorScoreDerivative a v γ t F' F'' (Z ω) i k ∂μ) =
          Real.sqrt t * ∑ j,
            DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω j) *
              ∫ ω, fieldD ω i j ∂μ by
                  rw [Fintype.sum_sum_type]
                  have hleft : (∑ j, DOZZ.gaussianCovariance μ
                      (fun ω => Z ω (Sum.inl i)) (fun ω => Z ω (Sum.inl j)) *
                        ∫ ω, kahaneSumVectorScoreDerivative a v γ t F' F'' (Z ω) i
                          (Sum.inl j) ∂μ) =
                      Real.sqrt t * ∑ j,
                        DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω j) *
                          ∫ ω, fieldD ω i j ∂μ := by
                    calc
                      _ = ∑ j, DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω j) *
                          (Real.sqrt t * ∫ ω, fieldD ω i j ∂μ) := by
                            apply Finset.sum_congr rfl
                            intro j hj
                            rw [gaussianCovariance_product_concat (PX := PX) (PY := PY) (X := X) (Y := Y) hX hY (Sum.inl i) (Sum.inl j)]
                            simp [fieldD, kahaneSumVectorScoreDerivative,
                              kahaneSumVectorFieldScoreDerivative, integral_const_mul]
                      _ = Real.sqrt t * ∑ j,
                          DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω j) *
                            ∫ ω, fieldD ω i j ∂μ := by
                              rw [Finset.mul_sum]
                              grind
                  have hright : (∑ j, DOZZ.gaussianCovariance μ
                      (fun ω => Z ω (Sum.inl i)) (fun ω => Z ω (Sum.inr j)) *
                        ∫ ω, kahaneSumVectorScoreDerivative a v γ t F' F'' (Z ω) i
                          (Sum.inr j) ∂μ) = 0 := by
                    apply Finset.sum_eq_zero
                    intro j hj
                    rw [gaussianCovariance_product_concat (PX := PX) (PY := PY) (X := X) (Y := Y) hX hY (Sum.inl i) (Sum.inr j)]
                    simp
                  grind]
              calc
                γ * (Real.sqrt t * ∑ j,
                    DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω j) *
                      ∫ ω, fieldD ω i j ∂μ) =
                    ∑ j, (γ * Real.sqrt t) *
                      (DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω j) *
                        ∫ ω, fieldD ω i j ∂μ) := by
                          rw [← mul_assoc, Finset.mul_sum]
                _ = Real.sqrt t * ∑ j,
                    DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω j) *
                      (γ * ∫ ω, fieldD ω i j ∂μ) := by
                          rw [Finset.mul_sum]
                          apply Finset.sum_congr rfl
                          intro j hj
                          ring) (by
      intro i
      have hsum : (∑ k, DOZZ.gaussianCovariance μ
          (fun ω => Z ω (Sum.inr i)) (fun ω => Z ω k) *
            ∫ ω, kahaneSumVectorScoreDerivative a v γ t F' F'' (Z ω) i k ∂μ) =
          Real.sqrt (1 - t) * ∑ j,
            DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω j) *
              ∫ ω, fieldD ω i j ∂μ := by
        rw [Fintype.sum_sum_type, show (∑ j, DOZZ.gaussianCovariance μ
            (fun ω => Z ω (Sum.inr i)) (fun ω => Z ω (Sum.inl j)) *
              ∫ ω, kahaneSumVectorScoreDerivative a v γ t F' F'' (Z ω) i
                (Sum.inl j) ∂μ) = 0 by
            apply Finset.sum_eq_zero
            intro j hj
            rw [gaussianCovariance_product_concat (PX := PX) (PY := PY) (X := X) (Y := Y) hX hY (Sum.inr i) (Sum.inl j)]
            simp, zero_add, show (∑ j, DOZZ.gaussianCovariance μ
            (fun ω => Z ω (Sum.inr i)) (fun ω => Z ω (Sum.inr j)) *
              ∫ ω, kahaneSumVectorScoreDerivative a v γ t F' F'' (Z ω) i
                (Sum.inr j) ∂μ) =
            Real.sqrt (1 - t) * ∑ j,
              DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω j) *
                ∫ ω, fieldD ω i j ∂μ by
            calc
              _ = ∑ j, DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω j) *
                  (Real.sqrt (1 - t) * ∫ ω, fieldD ω i j ∂μ) := by
                    apply Finset.sum_congr rfl
                    intro j hj
                    rw [gaussianCovariance_product_concat (PX := PX) (PY := PY) (X := X) (Y := Y) hX hY (Sum.inr i) (Sum.inr j)]
                    simp [fieldD, kahaneSumVectorScoreDerivative,
                      kahaneSumVectorFieldScoreDerivative, integral_const_mul]
              _ = Real.sqrt (1 - t) * ∑ j,
                  DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω j) *
                    ∫ ω, fieldD ω i j ∂μ := by
                      rw [Finset.mul_sum]
                      apply Finset.sum_congr rfl
                      intro j hj
                      ring]
      calc
        B i = γ * (∑ k, DOZZ.gaussianCovariance μ
            (fun ω => Z ω (Sum.inr i)) (fun ω => Z ω k) *
            ∫ ω, kahaneSumVectorScoreDerivative a v γ t F' F'' (Z ω) i k ∂μ) := rfl.trans (by rw [← kahaneSumVectorScore_gaussian_integration_by_parts (PX := PX) (PY := PY) (X := X) (Y := Y) (v := v) (t := t) (F' := F') (F'' := F'') (c := c) (M := M) (k := Sum.inr i) a hF'meas γ hF''meas hM i hX hY hF' hc hGbound hDbound])
        _ = Real.sqrt (1 - t) * ∑ j,
            DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω j) * Hbar i j := by
              rw [hsum]
              simp only [Hbar]
              calc
                γ * (Real.sqrt (1 - t) * ∑ j,
                    DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω j) *
                      ∫ ω, fieldD ω i j ∂μ) =
                    ∑ j, (γ * Real.sqrt (1 - t)) *
                      (DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω j) *
                        ∫ ω, fieldD ω i j ∂μ) := by
                          rw [← mul_assoc, Finset.mul_sum]
                _ = Real.sqrt (1 - t) * ∑ j,
                    DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω j) *
                      (γ * ∫ ω, fieldD ω i j ∂μ) := by
                          rw [Finset.mul_sum]
                          apply Finset.sum_congr rfl
                          intro j hj
                          ring) (by
      intro i j
      have hintD := hScoreInt i
      have hintK := hKInt i j
      have hintField := hFieldDInt i j
      have hpoint ω : γ * fieldD ω i j =
          γ ^ 2 * K ω i j + if i = j then γ ^ 2 * score ω i else 0 := by
        simp only [fieldD, kahaneSumVectorFieldScoreDerivative,
          finiteChaosVectorTestScoreDerivative]
        by_cases hij : i = j
        · subst j
          dsimp [score, K, kahaneSumVectorScore, finiteChaosVectorTestScore]
          simp_all
          ring_nf
        · simp only [ite_eq_right hij]
          dsimp [score, K, kahaneSumVectorScore, finiteChaosVectorTestScore]
          ring
      have hintRhs : Integrable (fun ω => γ ^ 2 * K ω i j +
          if i = j then γ ^ 2 * score ω i else 0) μ := by
        by_cases hij : i = j
        · subst j
          rw [show (fun ω  => γ ^ 2 * K ω i i +
              if i = i then γ ^ 2 * score ω i else 0) =
              fun ω => γ ^ 2 * K ω i i + γ ^ 2 * score ω i by
              funext ω
              simp]
          exact (hintK.const_mul (γ ^ 2)).add (by fun_prop)
        · simpa [hij] using hintK.const_mul (γ ^ 2)
      calc
        Hbar i j = ∫ ω, γ * fieldD ω i j ∂μ := by
          dsimp [Hbar]
          exact (integral_const_mul γ fun ω => fieldD ω i j).symm
        _ = ∫ ω, γ ^ 2 * K ω i j + if i = j then γ ^ 2 * score ω i else 0 ∂μ := by
          apply integral_congr_ae
          exact ae_of_all μ hpoint
        _ = γ ^ 2 * Kbar i j + if i = j then γ ^ 2 * Dbar i else 0 := by
          by_cases hij : i = j
          · subst j
            rw [show (fun ω : ΩX × ΩY => γ ^ 2 * K ω i i +
                if i = i then γ ^ 2 * score ω i else 0) =
                fun ω => γ ^ 2 * K ω i i + γ ^ 2 * score ω i by
                funext ω
                simp, integral_add (hintK.const_mul _) (hintD.const_mul _), integral_const_mul,
              integral_const_mul]
            simp [Kbar, Dbar, K, score, v, Z]
            dsimp [μ]
          · rw [show (fun ω : ΩX × ΩY => γ ^ 2 * K ω i j +
                if i = j then γ ^ 2 * score ω i else 0) =
                fun ω => γ ^ 2 * K ω i j by
                funext ω
                simp [hij], integral_const_mul]
            change γ ^ 2 * (∫ ω, K ω i j ∂μ) =
              γ ^ 2 * Kbar i j + if i = j then γ ^ 2 * Dbar i else 0
            simp [hij, Kbar])
  grind

end DOZZ.Proofs

section

open MeasureTheory ProbabilityTheory

open scoped Distributions Topology

namespace DOZZ.Proofs

theorem kahaneSumVectorField_abs_sum_le
    {ι : Type*} [Fintype ι]
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) (z : Sum ι ι → ℝ) :
     ∑ i, |kahaneSumVectorField t z i|  ≤ ∑ k, |z k| := by
  classical
  calc
    _ ≤ ∑ i, (|z (Sum.inl i)| + |z (Sum.inr i)|) := by
      apply Finset.sum_le_sum
      intro i hi
      exact ((abs_add_le ..).trans_eq (by
rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)])).trans (by
              apply add_le_add
              · exact (mul_le_mul_of_nonneg_right (by
                    have hs := Real.sq_sqrt (le_of_lt ht)
                    nlinarith) (abs_nonneg _)).trans_eq (one_mul _)
              · exact (mul_le_mul_of_nonneg_right (by
                    have hpos : 0 < 1 - t := by linarith
                    have hs := Real.sq_sqrt (le_of_lt hpos)
                    nlinarith) (abs_nonneg _)).trans_eq (one_mul _))
    _ = ∑ i, |z (Sum.inl i)| + ∑ i, |z (Sum.inr i)| := by
      rw [Finset.sum_add_distrib]
    _ = _ := by simp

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
  have hB₂ : 0 ≤ B₂ := by
    grind [norm_nonneg]
  letI  := hX.1
  letI  := hY.1
  let μ  := PX.prod PY
  let v : ι → ℝ := fun i => t * vX i + (1 - t) * vY i
  let Z : ΩX × ΩY → Sum ι ι → ℝ := fun ω k => match k with
    | Sum.inl i => X ω.1 i
    | Sum.inr i => Y ω.2 i
  have hZ  :=
    independent_product_concat_isCenteredJointlyGaussian hX hY
  let c : Sum ι ι → ℝ := fun _ => 2 * |γ|
  have hEnv  := centeredJointlyGaussian_abs_linear_exp_integrable hZ c
  have hCoordEnv k  :=
    centeredJointlyGaussian_coordinate_mul_abs_linear_exp_integrable k hZ c
  let score : ΩX × ΩY → ι → ℝ := fun ω =>
    kahaneSumVectorScore a v γ t F' (Z ω)
  let fieldD : ΩX × ΩY → ι → ι → ℝ := fun ω =>
    kahaneSumVectorFieldScoreDerivative a v γ t F' F'' (Z ω)
  let K : ΩX × ΩY → ι → ι → ℝ := fun ω i j =>
    finiteChaosVectorWeight a v γ (kahaneSumVectorField t (Z ω)) i *
      finiteChaosVectorWeight a v γ (kahaneSumVectorField t (Z ω)) j *
      F'' (finiteChaosVectorMass a v γ (kahaneSumVectorField t (Z ω)))
  obtain ⟨M, hM, hscoreBound⟩ :=
    finiteChaosVectorTestScore_exp_growth_bounds γ a v (by
      by_contra h
      have hbound := hF'bound 0
      grind [norm_nonneg]) hB₂ hF'bound hF''bound
  have hsum_le z :
      2 * (|γ| * ∑ i, |kahaneSumVectorField t z i|) ≤
        ∑ k, c k * |z k| := by
    have hfield : ∑ i, |kahaneSumVectorField t z i| ≤
        ∑ i, |z (Sum.inl i)| + ∑ i, |z (Sum.inr i)| := (kahaneSumVectorField_abs_sum_le t ht ht1 z).trans_eq (by simp)
    simp only [Fintype.sum_sum_type, c]
    calc
      2 * (|γ| * ∑ i, |kahaneSumVectorField t z i|) ≤
          2 * (|γ| * (∑ i, |z (Sum.inl i)| + ∑ i, |z (Sum.inr i)|)) := by
            gcongr
      _ = 2 * |γ| * (∑ i, |z (Sum.inl i)| + ∑ i, |z (Sum.inr i)|) := by
        ring
      _ = ∑ i, 2 * |γ| * |z (Sum.inl i)| +
          ∑ i, 2 * |γ| * |z (Sum.inr i)| := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        ring
  have hscoreBound' z i :
      ‖kahaneSumVectorScore a v γ t F' z i‖ ≤
        M * Real.exp (∑ k, c k * |z k|) := (hscoreBound (kahaneSumVectorField t z) i i).1.trans (by bound)
  have hderivBound' z i k :
      ‖kahaneSumVectorScoreDerivative a v γ t F' F'' z i k‖ ≤
        M * Real.exp (∑ j, c j * |z j|) := by
    cases k with
    | inl j =>
        calc
          ‖Real.sqrt t * kahaneSumVectorFieldScoreDerivative a v γ t F' F'' z i j‖ =
              Real.sqrt t * ‖kahaneSumVectorFieldScoreDerivative a v γ t F' F'' z i j‖ := by
                simp
          _ ≤ M * Real.exp (∑ l, c l * |z l|) := ((mul_le_mul_of_nonneg_left
(hscoreBound (kahaneSumVectorField t z) i j).2 (Real.sqrt_nonneg _)).trans ((mul_le_mul_of_nonneg_right (by
                          have hs := Real.sq_sqrt (le_of_lt ht)
                          nlinarith) (by positivity)).trans_eq (one_mul _))).trans (by bound)
    | inr j =>
        calc
          ‖Real.sqrt (1 - t) * kahaneSumVectorFieldScoreDerivative a v γ t F' F'' z i j‖ =
              Real.sqrt (1 - t) *
                ‖kahaneSumVectorFieldScoreDerivative a v γ t F' F'' z i j‖ := by
                  simp
          _ ≤ M * Real.exp (2 * (|γ| * ∑ l, |kahaneSumVectorField t z l|)) := (mul_le_mul_of_nonneg_left
                (hscoreBound (kahaneSumVectorField t z) i j).2
                (Real.sqrt_nonneg _)).trans ((mul_le_mul_of_nonneg_right (by
                                           have hs := Real.sq_sqrt (le_of_lt (by linarith : 0 < 1 - t))
                                           nlinarith) (by positivity)).trans_eq (one_mul _))
          _ ≤ M * Real.exp (∑ l, c l * |z l|) := by
                bound
  have hZae : AEMeasurable (Z) μ := by
    apply AEMeasurable.of_eval
    intro k
    cases k with
    | inl i =>
        exact (show AEMeasurable (fun ω => X ω i) (μ.map Prod.fst) by
            rw [measurePreserving_fst.map_eq]
            exact hX.2.1 i).comp_measurable measurable_fst
    | inr i =>
        exact (show AEMeasurable (fun ω => Y ω i) (μ.map Prod.snd) by
            rw [measurePreserving_snd.map_eq]
            exact hY.2.1 i).comp_measurable measurable_snd
  have hScoreAEMeas : ∀ i, AEStronglyMeasurable (fun ω => score ω i) μ := fun i => ((show ∀ i, Measurable (fun z => kahaneSumVectorScore a v γ t F' z i) by
      fun_prop [kahaneSumVectorScore, finiteChaosVectorTestScore, kahaneSumVectorField, finiteChaosVectorMass, finiteChaosVectorWeight]) i).aestronglyMeasurable.comp_aemeasurable hZae
  have hXae i  := (show AEMeasurable (fun ω => X ω i) (μ.map Prod.fst) by
                                                    rw [measurePreserving_fst.map_eq]
                                                    exact hX.2.1 i).comp_measurable measurable_fst
  have hYae i : AEMeasurable (fun ω  => Y ω.2 i) μ := (show AEMeasurable (fun ω => Y ω i) (μ.map Prod.snd) by
                                                    rw [measurePreserving_snd.map_eq]
                                                    exact hY.2.1 i).comp_measurable measurable_snd
  have hScoreInt : ∀ i, Integrable (fun ω => score ω i) μ := by
    intro i
    apply hEnv.const_mul M |>.mono'
    · exact hScoreAEMeas i
    · filter_upwards [] with ω
      grind
  have hFieldDAEMeas : ∀ i j, AEStronglyMeasurable
      (fun ω => fieldD ω i j) μ := fun i j => ((show ∀ i j, Measurable
      (fun z => kahaneSumVectorFieldScoreDerivative a v γ t F' F'' z i j) by
      intro i j
      by_cases hij : i = j
      · simp [kahaneSumVectorFieldScoreDerivative,
          finiteChaosVectorTestScoreDerivative, hij]
        fun_prop [kahaneSumVectorField, finiteChaosVectorMass, finiteChaosVectorWeight]
      · simp [kahaneSumVectorFieldScoreDerivative,
          finiteChaosVectorTestScoreDerivative, hij]
        fun_prop [kahaneSumVectorField, finiteChaosVectorMass, finiteChaosVectorWeight]) i j).aestronglyMeasurable.comp_aemeasurable hZae
  obtain ⟨W, hW, hWeightBound⟩ :=
    finiteChaosVectorWeight_absExp_bound γ a v
  let c2 : Sum ι ι → ℝ := fun _ => 2 * |γ|
  have hKInt : ∀ i j, Integrable (fun ω => K ω i j) μ := by
    intro i j
    have hpoint z :
        ‖finiteChaosVectorWeight a v γ (kahaneSumVectorField t z) i *
          finiteChaosVectorWeight a v γ (kahaneSumVectorField t z) j *
          F'' (finiteChaosVectorMass a v γ (kahaneSumVectorField t z))‖ ≤
        W ^ 2 * B₂ * Real.exp (∑ k, c2 k * |z k|) := by
      calc
        _ ≤ (W * Real.exp (|γ| * ∑ k, |kahaneSumVectorField t z k|)) ^ 2 * B₂ := by
          rw [norm_mul, norm_mul]
          exact (show ‖finiteChaosVectorWeight a v γ (kahaneSumVectorField t z) i‖ *
              ‖finiteChaosVectorWeight a v γ (kahaneSumVectorField t z) j‖ *
              ‖F'' (finiteChaosVectorMass a v γ (kahaneSumVectorField t z))‖ ≤
            (W * Real.exp (|γ| * ∑ k, |kahaneSumVectorField t z k|)) *
              (W * Real.exp (|γ| * ∑ k, |kahaneSumVectorField t z k|)) * B₂ by
              apply mul_le_mul
              · exact mul_le_mul (hWeightBound (kahaneSumVectorField t z) i) (hWeightBound (kahaneSumVectorField t z) j) (norm_nonneg _) (by positivity)
              · exact hF''bound _
              · positivity
              · positivity).trans_eq (by rw [pow_two])
        _ ≤ W ^ 2 * B₂ *
            Real.exp (2 * (|γ| * ∑ k, |kahaneSumVectorField t z k|)) := by
          have hExpSq x : Real.exp x ^ 2 = Real.exp (2 * x) := by
            calc
              _ = Real.exp x * Real.exp x := by rw [pow_two]
              _ = Real.exp (x + x) := by rw [← Real.exp_add]
              _ = Real.exp (2 * x) := by congr 1; ring
          calc
            _ = W ^ 2 * B₂ *
                Real.exp (|γ| * ∑ k, |kahaneSumVectorField t z k|) ^ 2 := by ring
            _ ≤ _ := Eq.trans_le (by rw [hExpSq]) le_rfl
        _ ≤ W ^ 2 * B₂ * Real.exp (∑ k, c2 k * |z k|) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left
                                  (mul_le_mul_of_nonneg_left (kahaneSumVectorField_abs_sum_le t ht ht1 z) (abs_nonneg γ)) (by norm_num)).trans_eq (by
              simp only [Fintype.sum_sum_type, c2]
              calc
                _ = 2 * |γ| * (∑ i, |z (Sum.inl i)| + ∑ i, |z (Sum.inr i)|) := by ring
                _ = _ := by
                  rw [← Finset.mul_sum, ← Finset.mul_sum]
                  ring))
    apply (centeredJointlyGaussian_abs_linear_exp_integrable hZ c2).const_mul (W ^ 2 * B₂) |>.mono'
    · exact (show ∀ i j, AEStronglyMeasurable (fun ω => K ω i j) μ by
          intro i j
          exact ((show ∀ i j, Measurable (fun z =>
            finiteChaosVectorWeight a v γ (kahaneSumVectorField t z) i *
              finiteChaosVectorWeight a v γ (kahaneSumVectorField t z) j *
              F'' (finiteChaosVectorMass a v γ (kahaneSumVectorField t z))) by
              intro i j
              fun_prop [kahaneSumVectorField, finiteChaosVectorMass, finiteChaosVectorWeight]) i j).aestronglyMeasurable.comp_aemeasurable hZae) i j
    · filter_upwards [] with ω
      simpa [K, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by positivity)
          (Real.exp_nonneg _))] using hpoint (Z ω)
  exact kahaneSmoothInterpolation_integrand_nonpos_of_gaussian_ibp a hF'meas γ hF''meas hM hX hY ha hF' hF''nonneg ht ht1 hvX hvY hcov (fun _ => by positivity) hscoreBound' hderivBound' hScoreInt (by
      intro i
      apply (show Integrable (fun ω => M * |Z ω (Sum.inl i)| *
          Real.exp (∑ k, c k * |Z ω k|)) μ by
          convert (hCoordEnv (Sum.inl i)).norm.const_mul M using 1
          ext ω
          simp [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
          ring).mono' ((hXae i).aestronglyMeasurable.mul (hScoreAEMeas i))
      filter_upwards [] with ω
      change ‖X ω.1 i * score ω i‖ ≤
        M * |Z ω (Sum.inl i)| * Real.exp (∑ k, c k * |Z ω k|)
      exact Eq.trans_le (by rw [norm_mul, Real.norm_eq_abs]) ((mul_le_mul_of_nonneg_left (hscoreBound' (Z ω) i) (abs_nonneg _)).trans_eq (by ring))) (by
      intro i
      apply (show Integrable (fun ω => M * |Z ω (Sum.inr i)| *
          Real.exp (∑ k, c k * |Z ω k|)) μ by
          convert (hCoordEnv (Sum.inr i)).norm.const_mul M using 1
          ext ω
          simp [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
          ring).mono' ((hYae i).aestronglyMeasurable.mul (hScoreAEMeas i))
      filter_upwards [] with ω
      calc
        ‖Y ω.2 i * score ω i‖ = |Y ω.2 i| * ‖score ω i‖ := by
          rw [norm_mul, Real.norm_eq_abs]
        _ ≤ M * |Y ω.2 i| * Real.exp (∑ k, c k * |Z ω k|) := (mul_le_mul_of_nonneg_left (hscoreBound' (Z ω) i) (abs_nonneg _)).trans_eq (by ring)) (by
      intro i j
      apply hEnv.const_mul M |>.mono'
      · exact hFieldDAEMeas i j
      · filter_upwards [] with ω
        calc
          ‖fieldD ω i j‖ ≤ M * Real.exp
              (2 * (|γ| * ∑ k, |kahaneSumVectorField t (Z ω) k|)) := by
            simpa [fieldD, kahaneSumVectorFieldScoreDerivative] using (hscoreBound (kahaneSumVectorField t (Z ω)) i j).2
          _ ≤ M * Real.exp (∑ k, c k * |Z ω k|) := by
            apply mul_le_mul_of_nonneg_left _ hM
            exact Real.exp_le_exp.mpr (hsum_le (Z ω))) hKInt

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
      (fun ω  => F (kahaneInterpolatedMass X Y vX vY a γ s ω)) (PX.prod PY))
    (hInt : Integrable
      (fun ω  => F (kahaneInterpolatedMass X Y vX vY a γ t ω)) (PX.prod PY))
    (hDMeas : AEStronglyMeasurable
      (fun ω  => kahaneInterpolatedTestDerivative X Y vX vY a γ F' t ω)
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
      (fun s => ∫ ω ,
        F (kahaneInterpolatedMass X Y vX vY a γ s ω) ∂(PX.prod PY))
      (∫ ω ,
        kahaneInterpolatedTestDerivative X Y vX vY a γ F' t ω ∂(PX.prod PY)) t ∧
    (∫ ω ,
      kahaneInterpolatedTestDerivative X Y vX vY a γ F' t ω ∂(PX.prod PY)) ≤ 0 := ⟨kahaneInterpolatedExpectation_hasDerivAt X Y vX vY a γ hF hε hεleft hεright hMeas hInt hDMeas hb hbound, kahaneSmoothInterpolation_integrand_nonpos_of_bounded_derivatives
                                                                               PX PY X Y hX hY a vX vY ha γ t F' F'' B₁ B₂ hF'meas hF''meas hF'
                                                                               hF'bound hF''bound hF''nonneg (by linarith) (by linarith) hvX hvY hcov⟩

end DOZZ.Proofs

end

namespace DOZZ.Proofs

variable {Ω ΩX ΩY ι κ : Type*} [MeasurableSpace ΩX] [MeasurableSpace Ω] [MeasurableSpace ΩY]
  [Fintype ι] [Fintype κ] {PX : Measure ΩX} [Nonempty κ] {PY : Measure ΩY} {X : ΩX → ι → ℝ}
  {P : Measure Ω} {Y : ΩY → ι → ℝ} (a : ι → ℝ) {F' : ℝ → ℝ} [IsFiniteMeasure P] {F'' : ℝ → ℝ}
  (hX : DOZZ.IsCenteredJointlyGaussian PX X) {t : ℝ} (hY : DOZZ.IsCenteredJointlyGaussian PY Y)
  {m : Ω → ℝ} (γ : ℝ) (hF''meas : Measurable F'') (ε : ℝ) (i : ι)

/-- One Wick exponential is bounded by the common endpoint absolute-exponential envelope. -/
theorem kahaneInterpolatedWick_le_absExp {x y vX vY : ι → ℝ} (hvX : ∀ i, 0 ≤ vX i) (hvY : ∀ i, 0 ≤ vY i) (ht : t ∈ Icc 0 1) :
    Real.exp (γ * (Real.sqrt t * x i + Real.sqrt (1 - t) * y i) -
      γ ^ 2 / 2 * (t * vX i + (1 - t) * vY i)) ≤
      Real.exp (|γ| * ∑ j, (|x j| + |y j|)) := by
  classical
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ _ :=
      sub_le_self _ (mul_nonneg (by positivity) (add_nonneg (mul_nonneg ht.1 (hvX i)) (mul_nonneg (by grind) (hvY i))))
    _ ≤ _ := LE.le.trans (by
          simpa only [abs_mul] using le_abs_self
            (γ * (Real.sqrt t * x i + Real.sqrt (1 - t) * y i))) (mul_le_mul_of_nonneg_left (by
      have hs : Real.sqrt t ≤ 1 := by
        simpa using  Real.sqrt_le_sqrt ht.2 
      have hs' : Real.sqrt (1 - t) ≤ 1 := by
        simp_all
      exact (abs_add_le ..).trans (Eq.trans_le (by
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _)]) (add_le_add
    (by simpa using mul_le_mul_of_nonneg_right hs (by positivity))
    (by simpa using mul_le_mul_of_nonneg_right hs' (by positivity))))) (abs_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.single_le_sum 
                                          (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
                                          (Finset.mem_univ i)) (abs_nonneg _)

/-- The scalar interpolation score has a polynomial envelope away from the endpoints. -/
theorem kahaneInterpolatedScore_abs_le {x y : ι → ℝ} (vX vY : ι → ℝ) (hε : 0 < ε) (ht : ε ≤ t) (ht' : ε ≤ 1 - t) :
    |γ * (x i / (2 * Real.sqrt t) - y i / (2 * Real.sqrt (1 - t))) -
      γ ^ 2 / 2 * (vX i - vY i)| ≤
      |γ| / (2 * Real.sqrt ε) *  ∑ j, (|x j| + |y j|)  +
        γ ^ 2 / 2 * ∑ j, |vX j - vY j| := by
  classical
  have hst : 0 < 2 * Real.sqrt t := mul_pos (by norm_num)
    (Real.sqrt_pos.mpr (hε.trans_le ht))
  have hst' : 0 < 2 * Real.sqrt _ := mul_pos (by norm_num)
    (Real.sqrt_pos.mpr (hε.trans_le ht'))
  have hx : |x i / (2 * Real.sqrt t)| ≤ |x i| / (2 * Real.sqrt ε) := by
    rw [abs_div, abs_of_pos hst]
    gcongr
  have hy : |y i / (2 * Real.sqrt (1 - t))| ≤ |y i| / (2 * Real.sqrt ε) := by
    rw [abs_div, abs_of_pos hst']
    gcongr
  have hcoord : _ ≤ ∑ j, (_ + |y j|) :=
    Finset.single_le_sum (f := fun j => |x j| + |y j|)
      (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.mem_univ i)
  have hv : _ ≤ ∑ j, |_ - vY j| :=
    Finset.single_le_sum (f := fun j => |vX j - vY j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  calc
    _ ≤ |γ * (x i / (2 * Real.sqrt t) - y i / (2 * Real.sqrt (1 - t)))| +
        |γ ^ 2 / 2 * (vX i - vY i)| := by
      grind
    _ = |γ| * |x i / (2 * Real.sqrt t) - y i / (2 * Real.sqrt (1 - t))| +
        γ ^ 2 / 2 * |vX i - vY i| := by
      grind
    _ ≤ |γ| * (|x i| / (2 * Real.sqrt ε) + |y i| / (2 * Real.sqrt ε)) +
        γ ^ 2 / 2 * |vX i - vY i| := by
      grind [add_le_add, mul_le_mul_of_nonneg_left, abs_nonneg]
    _ ≤ _ := Eq.trans_le (by ring) (add_le_add
 (mul_le_mul_of_nonneg_left hcoord (by positivity))
 (mul_le_mul_of_nonneg_left hv (by positivity)))

include hX hY

/-- The common endpoint envelope is integrable for arbitrary, possibly singular Gaussian laws. -/
theorem kahaneEndpointAbsExp_integrable :
    Integrable (fun ω  =>
      Real.exp (|γ| * ∑ i, (|X ω.1 i| + |Y ω.2 i|))) (PX.prod PY) := by
  classical
  simpa [Finset.sum_add_distrib, Finset.mul_sum, mul_add] using  centeredJointlyGaussian_abs_linear_exp_integrable (independent_product_concat_isCenteredJointlyGaussian hX hY) fun _ => |γ|

/-- The locally uniform test-derivative envelope is integrable. -/
theorem kahaneInterpolatedDerivativeEnvelope_integrable (vX vY : ι → ℝ) (B : ℝ) :
    Integrable (fun ω  =>
      B * (∑ i, a i) * Real.exp (|γ| * ∑ i, (|X ω.1 i| + |Y ω.2 i|)) *
        (|γ| / (2 * Real.sqrt ε) *  ∑ i, (|X ω.1 i| + |Y ω.2 i|)  +
          γ ^ 2 / 2 * ∑ i, |vX i - vY i|)) (PX.prod PY) := by
  classical
  apply ((((integrable_finsetSum Finset.univ
   fun i _ => (show Integrable (fun ω  => (|X ω.1 i| + |Y ω.2 i|) * Real.exp (|γ| * ∑ j, (|X ω.1 j| + |Y ω.2 j|))) (PX.prod PY) by
      classical
      have h k :=
        (centeredJointlyGaussian_coordinate_mul_abs_linear_exp_integrable k (independent_product_concat_isCenteredJointlyGaussian hX hY) fun _ => |γ|).abs
      simp_all [Finset.sum_add_distrib, Finset.mul_sum, add_mul, mul_add])).const_mul (|γ| / (2 * Real.sqrt ε))).add
 ((kahaneEndpointAbsExp_integrable hX hY γ).const_mul (γ ^ 2 / 2 * ∑ i, |vX i - vY i|))).const_mul (B * ∑ i, a i)).congr
  filter_upwards [] with ω
  simp
  rw [← Finset.sum_mul]
  ring

include hF''meas

/-- Smooth convex tests with bounded first and second derivatives satisfy finite Kahane order. -/
theorem kahane_finite_smooth_convex (ha : ∀ i, 0 ≤ a i) {F : ℝ → ℝ} {B₁ B₂ : ℝ} (hF : ∀ x, HasDerivAt F (F' x) x) (hF' : ∀ x, HasDerivAt F' (F'' x) x) (hB₁ : ∀ x, ‖F' x‖ ≤ B₁) (hB₂ : ∀ x, ‖F'' x‖ ≤ B₂) (hF''nonneg : ∀ x, 0 ≤ x → 0 ≤ F'' x) (hcov : ∀ i j,
      DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω j) ≤
        DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω j)) :
    (∫ ω, F (DOZZ.finiteChaosMass PX X a γ ω) ∂PX) ≤
      ∫ ω, F (DOZZ.finiteChaosMass PY Y a γ ω) ∂PY := by
  classical
  let  := hX.1
  let  := hY.1
  let μ := PX.prod PY
  let vX : ι → ℝ := fun i => DOZZ.gaussianVariance PX fun ω => X ω i
  let vY : ι → ℝ := fun i => DOZZ.gaussianVariance PY fun ω => Y ω i
  let M  := kahaneInterpolatedMass X Y vX vY a γ
  let T : ℝ → ΩX × ΩY → ℝ := fun t ω => F (M t ω)
  let D  := kahaneInterpolatedTestDerivative X Y vX vY a γ F'
  let φ : ℝ → ℝ := fun t => ∫ ω, T t ω ∂μ
  have hFcont  := continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt
  have hF'cont  := continuous_iff_continuousAt.mpr fun x => (hF' x).continuousAt
  have hB₁nonneg : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0)
  have hvX i : 0 ≤ vX i := integral_nonneg fun ω => mul_self_nonneg _
  have hvY i : 0 ≤ vY i := integral_nonneg fun ω => mul_self_nonneg _
  have hV : AEMeasurable _ μ :=
    (aemeasurable_pi_iff.mpr hX.2.1).comp_fst.prodMk
      (aemeasurable_pi_iff.mpr hY.2.1).comp_snd
  have hM s : AEMeasurable (M s) μ := by
    have h : Measurable (fun z : (ι → ℝ) × (ι → ℝ) =>
        ∑ i, a i * Real.exp (γ * (Real.sqrt s * z.1 i + Real.sqrt (1 - s) * z.2 i) -
          γ ^ 2 / 2 * (s * vX i + (1 - s) * vY i))) := by fun_prop
    change AEMeasurable (fun ω => M s ω) μ
    simpa only [Function.comp_def, M, kahaneInterpolatedMass] using h.comp_aemeasurable hV
  have hT s  :=
    (hFcont.measurable.comp_aemeasurable (hM s)).aestronglyMeasurable
  have hD s : AEStronglyMeasurable (D s) μ := by
    have h : Measurable (fun z : (ι → ℝ) × (ι → ℝ) =>
        kahaneInterpolatedTestDerivative (fun x => x) (fun x => x) vX vY a γ F' s z) := by
      unfold kahaneInterpolatedTestDerivative kahaneInterpolatedMass
      fun_prop
    change AEStronglyMeasurable (fun ω => D s ω) μ
    exact (h.comp_aemeasurable hV).aestronglyMeasurable
  have hFgrowth x : ‖F x‖ ≤ ‖F 0‖ + B₁ * ‖x‖ := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Set.univ) (fun y _ => (hF y).hasDerivWithinAt)
      (fun y _ => hB₁ y) convex_univ (mem_univ (0 : ℝ)) (mem_univ x)
    simp only [sub_zero] at h
    calc
      _ ≤ ‖F x - F 0‖ + ‖F 0‖ := by
        simpa using norm_add_le (F x - F 0) (F 0)
      _ ≤ _ := by linarith
  let b : ΩX × ΩY → ℝ := fun ω => ‖F 0‖ + B₁ * (∑ i, a i) *
    Real.exp (|γ| * ∑ i, (|X ω.1 i| + |Y ω.2 i|))
  have hb : Integrable b μ := (integrable_const _).add
    ((kahaneEndpointAbsExp_integrable hX hY γ).const_mul _)
  have hbound s (hs : s ∈ Icc _ 1) ω : ‖T s ω‖ ≤ b ω := (hFgrowth _).trans (by
                                                                apply add_le_add le_rfl
                                                                simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
                                                                  (by
                                                                    classical
                                                                    calc
                                                                      _ ≤ ∑ i, a i * Real.exp (|γ| * ∑ j, (|X ω.1 j| + |Y ω.2 j|)) := (norm_sum_le _ _).trans (by
                                                                            apply Finset.sum_le_sum
                                                                            intro i hi
                                                                            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha i),
                                                                              abs_of_nonneg (Real.exp_nonneg _)]
                                                                            exact mul_le_mul_of_nonneg_left
                                                                              (kahaneInterpolatedWick_le_absExp γ i hvX hvY hs) (ha i))
                                                                      _ = _ := by rw [Finset.sum_mul]) hB₁nonneg)
  have hInt s hs  :=
    hb.mono' (hT s) (ae_of_all _ (hbound s hs))
  have hcont : ContinuousOn φ (Icc (0 : ℝ) 1) := by
    apply continuousOn_of_dominated (fun s _ => hT s) (fun s hs => ae_of_all _ (hbound s hs)) hb
    filter_upwards [] with ω
    fun_prop [kahaneInterpolatedMass]
  have hderiv t (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt φ (∫ ω, D t ω ∂μ) t ∧ (∫ ω, D t ω ∂μ) ≤ 0 := by
    let ε  := min t (1 - t) / 4
    have htpos  := ht.1
    have htpos' : 0 < 1 - t := by grind
    have hε : 0 < ε := by positivity
    have hεt : 4 * ε ≤ t := by grind
    have hεt' : 4 * ε ≤ 1 - t := by grind
    exact kahaneSmoothInterpolationExpectation_hasDerivAt_nonpos
      PX PY X Y hX hY a vX vY ha γ t ε F F' F'' B₁ B₂ hF hF'
      hF'cont.measurable hF''meas hB₁ hB₂ hF''nonneg hε (by linarith) (by linarith)
      (Filter.Eventually.of_forall hT) (hInt t ⟨ht.1.le, ht.2.le⟩) (hD t)
      _ (kahaneInterpolatedDerivativeEnvelope_integrable a hX hY γ ε vX vY B₁) (by
        filter_upwards [] with ω s hs
        have hsabs : |s - t| < ε := by assumption
        have ht : ε ≤ s := (by grind)
        have ht' : ε ≤ 1 - s := (by grind)
        classical
        unfold kahaneInterpolatedTestDerivative
        rw [norm_mul]
        calc
          _ ≤ B₁ * ∑ i, a i *  Real.exp (|γ| * ∑ i, (|X ω.1 i| + |Y ω.2 i|))  * (|γ| / (2 * Real.sqrt ε) *  ∑ i, (|X ω.1 i| + |Y ω.2 i|)  +
                           γ ^ 2 / 2 * ∑ i, |vX i - vY i|) := (mul_le_mul (hB₁ _) (norm_sum_le _ _) (norm_nonneg _) hB₁nonneg).trans (by
                apply mul_le_mul_of_nonneg_left _ hB₁nonneg
                apply Finset.sum_le_sum
                intro i hi
                rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (ha i),
                  abs_of_nonneg (Real.exp_nonneg _)]
                exact mul_le_mul
                  (mul_le_mul_of_nonneg_left
                    (kahaneInterpolatedWick_le_absExp (t := s) γ i hvX hvY ⟨hε.le.trans ht, by linarith⟩) (ha i))
                  (kahaneInterpolatedScore_abs_le γ ε i vX vY hε ht ht')
                  (abs_nonneg _) (mul_nonneg (ha i) (Real.exp_nonneg _)))
          _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]; ring) (fun _ => rfl) (fun _ => rfl) hcov
  have hend : φ 1 ≤ φ 0 := by
      have hderiv := (fun t ht => (hderiv t ht).1)
      have hanti  :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont
          (fun t ht => (hderiv t (by simpa using ht)).differentiableAt.differentiableWithinAt)
          fun t ht => by
           rw [(hderiv t (by simpa using ht)).deriv]
           simp_all
      bound
  have hzero : φ 0 = ∫ ω, F (DOZZ.finiteChaosMass PY Y a γ ω) ∂PY := by
    dsimp [φ, T, M, μ, kahaneInterpolatedMass]
    simp
    change (∫ ω , F (DOZZ.finiteChaosMass PY Y a γ ω.2) ∂PX.prod PY) = _
    simpa using integral_fun_snd (μ := PX) (ν := PY) fun ω => F (DOZZ.finiteChaosMass PY Y a γ ω)
  have hone : φ 1 = ∫ ω, F (DOZZ.finiteChaosMass PX X a γ ω) ∂PX := by
    dsimp [φ, T, M, μ, kahaneInterpolatedMass]
    simp
    change (∫ ω , F (DOZZ.finiteChaosMass PX X a γ ω.1) ∂PX.prod PY) = _
    simpa using integral_fun_fst (μ := PX) (ν := PY) fun ω => F (DOZZ.finiteChaosMass PX X a γ ω)
  linarith

omit hX hY hF''meas

/-- An affine maximum applied to an integrable mass is integrable. -/
theorem affineMax_comp_integrable (hm : Integrable m P) (a b : κ → ℝ) : Integrable (fun ω => affineMax a b (m ω)) P := by
  obtain ⟨C, hC, hbound⟩ := affineMax_linear_growth a b
  apply ((hm.norm.add (integrable_const 1)).const_mul C).mono'
    ((show Continuous (affineMax a b) by
      classical
      apply Continuous.finset_sup'_apply <;> fun_prop).measurable.comp_aemeasurable hm.aemeasurable).aestronglyMeasurable
  simp_all

/-- Smooth affine maxima converge in expectation for any integrable mass. -/
theorem affineSoftMax_integral_tendsto (hm : Integrable m P) (a b : κ → ℝ) :
    Tendsto (fun n : ℕ => ∫ ω, affineSoftMax a b (n + 1) (m ω) ∂P) atTop
      (𝓝 (∫ ω, affineMax a b (m ω) ∂P)) := by
  obtain ⟨C, hC, hbound⟩ := affineMax_linear_growth a b
  let L : ℝ := Real.log (Fintype.card κ)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hboundInt  :=
    ((hm.norm.add (integrable_const 1)).const_mul C).add (integrable_const L)
  apply tendsto_integral_of_dominated_convergence  fun ω => C * (‖m ω‖ + 1) + L 
  · intro n
    have hcont : Continuous (affineSoftMax a b (n + 1)) :=
      continuous_iff_continuousAt.mpr fun x =>
        (affineSoftMax_hasDerivAt _ x a b (by positivity)).continuousAt
    fun_prop
  · assumption
  · intro n
    filter_upwards [] with ω
    have h := affineSoftMax_bounds (m ω) a b (n + 1) (by positivity)
    have herr : L / (n + 1) ≤ L := by
      bound
    exact (show |affineSoftMax ..| ≤
        |affineMax a b (m ω)| + L by grind).trans (add_le_add (by bound) le_rfl)
  · exact ae_of_all _ fun ω =>  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using tendsto_const_nhds.add ((tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).const_div_atTop (Real.log (Fintype.card κ))))
                           (fun n => (affineSoftMax_bounds (m ω) a b _ (by positivity)).1)
                           fun n => (affineSoftMax_bounds (m ω) a b _ (by positivity)).2 

include hX hY

/-- Finite maxima of affine functions have the covariance-ordered Kahane expectation inequality. -/
theorem kahane_finite_affine_max (ha : ∀ i, 0 ≤ a i) (c d : κ → ℝ) (hcov : ∀ i j,
      DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω j) ≤
        DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω j)) :
    (∫ ω, affineMax c d (DOZZ.finiteChaosMass PX X a γ ω) ∂PX) ≤
      ∫ ω, affineMax c d (DOZZ.finiteChaosMass PY Y a γ ω) ∂PY := by
  let  := hX.1
  let  := hY.1
  have horder (n : ℕ) :
      (∫ ω, affineSoftMax c d (n + 1) (DOZZ.finiteChaosMass PX X a γ ω) ∂PX) ≤
        ∫ ω, affineSoftMax c d (n + 1) (DOZZ.finiteChaosMass PY Y a γ ω) ∂PY := by
    have hβ : 0 < (n : ℝ) + 1 := by positivity
    obtain ⟨B₁, B₂, hB₁, hB₂, hnonneg⟩ := affineSoftMax_derivative_bounds _ c d hβ.le
    apply kahane_finite_smooth_convex a hX hY γ _ ha (fun x => affineSoftMax_hasDerivAt _ x c d hβ.ne') (by
        intro x
        convert (show HasDerivAt (affineSoftMaxSlopeSum c d ((↑n + 1) : ℝ)) (((↑n + 1) : ℝ) * affineSoftMaxSlopeSquareSum c d ((↑n + 1) : ℝ) x) x by
            classical
            convert  HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
            (((((hasDerivAt_id x).const_mul (c i)).add_const (d i)).const_mul ((↑n + 1) : ℝ)).exp).const_mul (c i)  using 1
            · rfl
            · dsimp [affineSoftMaxSlopeSquareSum]
              rw [Finset.mul_sum]
              grind).div (affineSoftMaxSum_hasDerivAt _ x c d) (affineSoftMaxSum_pos ((↑n + 1) : ℝ) ..).ne' using 1
        · rfl
        · dsimp [affineSoftMaxSecondDeriv]
          ring) hB₁ hB₂ (fun x _ => hnonneg x) hcov
    change Measurable fun x => _
    unfold affineSoftMaxSecondDeriv affineSoftMaxSum
      affineSoftMaxSlopeSum affineSoftMaxSlopeSquareSum
    fun_prop
  exact le_of_tendsto_of_tendsto
    (affineSoftMax_integral_tendsto (finiteChaosMass_integral hX ..).1 c d)
    (affineSoftMax_integral_tendsto (finiteChaosMass_integral hY ..).1 c d) (Filter.Eventually.of_forall horder)

end DOZZ.Proofs
