module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part17
public import NearlyMinimax.Part32
public import NearlyMinimax.Part33
public import NearlyMinimax.Part34

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax
section
variable {Ω : Type*} [MeasurableSpace Ω]

def pairPilotCoefficient (bar : Covariate d × Covariate d → PairVector)
    (η : Ω → Covariate d × Covariate d → PairVector) (x w) := bar w + η x w

def pairPilotScoreKernel (θ : RegressionParameter d) (k) (hk : 0 < k)
    (bar : Covariate d × Covariate d → PairVector)
    (η : Ω → Covariate d × Covariate d → PairVector) (x : Ω × Ω) :
    Observation d × Observation d → ℝ :=
  pairScoreFieldKernel θ (pairPilotCoefficient bar η x.1) (pairPilotCoefficient bar η x.2)
    (sameLabelKernel (regularGridCell k hk))

def pairPilotNoiseKernel (k) (hk : 0 < k)
    (bar : Covariate d × Covariate d → PairVector)
    (η : Ω → Covariate d × Covariate d → PairVector) (x : Ω × Ω) :
    Observation d × Observation d → ℝ :=
  pairNoiseFieldKernel (pairPilotCoefficient bar η x.1) (pairPilotCoefficient bar η x.2)
    (sameLabelKernel (regularGridCell k hk))

def pairPilotScoreMean (θ k) (hk : 0 < k)
    (bar)
    (η : Ω → Covariate d × Covariate d → PairVector) (x) :=
  PairUStatistic.fieldPairMean (μ := observationLaw θ) (k ^ d)
    (pairPilotScoreKernel θ k hk bar η) x

def pairPilotNoiseMean (θ k) (hk : 0 < k)
    (bar)
    (η : Ω → Covariate d × Covariate d → PairVector) (x) :=
  PairUStatistic.fieldPairMean (μ := observationLaw θ) (k ^ d)
    (pairPilotNoiseKernel k hk bar η) x

theorem pairPilotScoreMean_eq_half_pilotMean (C θ) (hθ : Admissible C θ) (k hk bar)
    (η : Ω → Covariate d × Covariate d → PairVector) (x)
    (hi : Integrable (pairPilotScoreKernel θ k hk bar η x)
      ((observationLaw θ).prod (observationLaw θ))) :
    pairPilotScoreMean θ k hk bar η x = 1 / 2 *
      PilotFields.pilotMean (M := regularPairDesignMeasure θ k hk) bar η
        (boundedPairRegressionOperator C θ) x := by
  let := observationLaw_isProbability C θ hθ
  rw [pairPilotScoreMean]
  change k ^ d / 2 * ∫ z, pairPilotScoreKernel θ k hk bar η x z
    ∂(observationLaw θ).prod _ = _
  unfold pairPilotScoreKernel
  rw [pairScoreFieldKernel_mean C θ hθ _
    _ _ hi]
  calc
    _ = (1 / 2) * ((k : ℝ) ^ d * ∫ w, sameLabelKernel (regularGridCell k hk) w *
      ⟪pairPilotCoefficient bar η x.1 w,
        InnerProductSpace.rankOne ℝ (pairResponseVector (θ.regression w.1) (θ.regression w.2))
          (pairResponseVector (θ.regression w.1) (θ.regression w.2))
            (pairPilotCoefficient bar η x.2 w)⟫ ∂(designLaw θ).prod (designLaw θ)) := by ring
    _ = (1 / 2) * (∫ w, ⟪pairPilotCoefficient bar η x.1 w,
      InnerProductSpace.rankOne ℝ (pairResponseVector (θ.regression w.1) (θ.regression w.2))
        (pairResponseVector (θ.regression w.1) (θ.regression w.2))
          (pairPilotCoefficient bar η x.2 w)⟫ ∂regularPairDesignMeasure θ k hk) := by
      rw [regularPairDesignMeasure_integral C θ hθ k hk fun w =>
    ⟪pairPilotCoefficient bar η x.1 w,
      InnerProductSpace.rankOne ℝ (pairResponseVector (θ.regression w.1) (θ.regression w.2))
        (pairResponseVector (θ.regression w.1) (θ.regression w.2))
          (pairPilotCoefficient bar η x.2 w)⟫]; rfl
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [boundedPairRegressionOperator_eq_ae C θ hθ k hk] with w hw
      grind [pairPilotCoefficient]

theorem pairPilotNoiseMean_eq_half_pilotMean (C θ) (hθ : Admissible C θ) (k hk bar)
    (η : Ω → Covariate d × Covariate d → PairVector) (x)
    (hi : Integrable (pairPilotNoiseKernel k hk bar η x)
      ((observationLaw θ).prod (observationLaw θ))) :
    pairPilotNoiseMean θ k hk bar η x = 1 / 2 *
      PilotFields.pilotMean (M := regularPairDesignMeasure θ k hk) bar η
        (fun _ => pairNoiseOperator) x := by
  rw [pairPilotNoiseMean, PairUStatistic.fieldPairMean]
  have pairNoiseFieldKernel_mean (cA cB q) (hi : Integrable (pairNoiseFieldKernel cA cB q)
      ((observationLaw θ).prod (observationLaw θ))) : ∫ z, pairNoiseFieldKernel cA cB q z ∂(observationLaw θ).prod (observationLaw θ) =
    ∫ x : Covariate d × Covariate d, q x * ⟪cA x, pairNoiseOperator (cB x)⟫
      ∂(designLaw θ).prod (designLaw θ) := by
    rw [observationPair_integral_conditioning C θ hθ _ hi]
    apply integral_congr_ae
    filter_upwards [] with x
    change ∫ _u : ℝ × ℝ, q x * ⟪cA x, pairNoiseOperator _⟫
      ∂(θ.errors x.1).prod _ = _
    simp
  have h := pairNoiseFieldKernel_mean _
    _ _ hi
  unfold pairPilotNoiseKernel
  have hM := regularPairDesignMeasure_integral C θ hθ k hk fun w =>
    ⟪pairPilotCoefficient bar η x.1 w, pairNoiseOperator (pairPilotCoefficient bar η x.2 w)⟫
  simp only [smul_eq_mul, pairPilotCoefficient] at hM
  grind [PilotFields.pilotMean, pairPilotCoefficient]

section HalfMean
variable {W H : Type*} [MeasurableSpace W]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
variable {μ : Measure Ω} {M : Measure W} [IsProbabilityMeasure μ] [IsFiniteMeasure M]

theorem half_pilotMean_mean_eq (bar) (hbarMeas : Measurable bar) (hbar : MemLp bar 2 M)
     (hmη : Measurable fun z : Ω × W => η z.1 z.2)
    (hη : MemLp (fun z => η z.1 z.2) 2 (μ.prod M))
    (hcenter : ∀ᵐ w ∂M, ∫ x, η x w ∂μ = 0)
     (hmB : Measurable fun z : W × H => B z.1 z.2)
     (hcB : 0 ≤ cB) (hlam : 0 ≤ lam) (hbound : ∀ w, ‖B w‖ ≤ cB)
    (hsym : ∀ w a b, ⟪a, B w b⟫ = ⟪B w a, b⟫)
    (htest : ∀ v, MemLp v 2 M →
      ∫ x, PilotFields.test (M := M) η v x ^ 2 ∂μ ≤ lam * ∫ w, ‖v w‖ ^ 2 ∂M) :
    ∫ x, 1 / 2 * PilotFields.pilotMean (M := M) bar η B x ∂μ.prod μ =
      1 / 2 * ∫ w, ⟪bar w, B w (bar w)⟫ ∂M := by
  rw [integral_const_mul,
    PilotFields.pilotMean_mean_eq bar hbarMeas hbar hmη hη hcenter hmB hcB hlam hbound hsym htest]

theorem half_pilotMean_variance_transfer (bar) (hbarMeas : Measurable bar) (hbar : MemLp bar 2 M)
     (hmη : Measurable fun z : Ω × W => η z.1 z.2)
    (hη : MemLp (fun z => η z.1 z.2) 2 (μ.prod M))
    (hcenter : ∀ᵐ w ∂M, ∫ x, η x w ∂μ = 0)
     (hmB : Measurable fun z : W × H => B z.1 z.2)
     (hcB : 0 ≤ cB) (hlam : 0 ≤ lam) (hbound : ∀ w, ‖B w‖ ≤ cB)
    (hsym : ∀ w a b, ⟪a, B w b⟫ = ⟪B w a, b⟫)
    (htest : ∀ v, MemLp v 2 M →
      ∫ x, PilotFields.test (M := M) η v x ^ 2 ∂μ ≤ lam * ∫ w, ‖v w‖ ^ 2 ∂M)
    (G)
    (he : G =ᵐ[μ.prod μ] fun x => 1 / 2 * PilotFields.pilotMean (M := M) bar η B x) :
    MemLp G 2 (μ.prod μ) ∧
      ∫ x, (G x - ∫ z, G z ∂μ.prod μ) ^ 2 ∂μ.prod μ ≤
        3 / 4 * lam * cB ^ 2 * (2 * ∫ w, ‖bar w‖ ^ 2 ∂M +
          ∫ z : Ω × W, ‖η z.1 z.2‖ ^ 2 ∂μ.prod M) := by
  refine ⟨(((by
    have hBm := NearlyMinimax.PilotFields.operatorField_memLp hmB hbound hbarMeas hbar
    exact ((NearlyMinimax.PilotFields.fluctuation_memLp_two hmη hη hmB hcB hlam hbound htest hBm hBm).add
      (memLp_const _)).ae_eq
        (NearlyMinimax.PilotFields.pilotMean_eq_fluctuation_ae bar hbarMeas hbar hmη hη hmB hbound hsym).symm : MemLp (NearlyMinimax.PilotFields.pilotMean (M := M) bar η B) 2 (μ.prod μ))).const_mul (1 / 2)).ae_eq he.symm, ?_⟩
  have hMean := integral_congr_ae he
  have hSq : (fun x => (G x - ∫ z, G z ∂μ.prod μ) ^ 2) =ᵐ[μ.prod μ]
      fun x => (1 / 2 * PilotFields.pilotMean (M := M) bar η B x -
        ∫ z, 1 / 2 * PilotFields.pilotMean (M := M) bar η B z ∂μ.prod μ) ^ 2 := by
    filter_upwards [he] with x hx
    grind
  rw [integral_congr_ae hSq]
  rw [half_pilotMean_mean_eq bar hbarMeas hbar hmη hη hcenter hmB hcB hlam hbound hsym htest]
  have he : (fun x => (1 / 2 * PilotFields.pilotMean (M := M) bar η B x -
      1 / 2 * ∫ w, ⟪bar w, B w (bar w)⟫ ∂M) ^ 2) =
      fun x => 1 / 4 * (PilotFields.pilotMean (M := M) bar η B x -
        ∫ w, ⟪bar w, B w (bar w)⟫ ∂M) ^ 2 := by grind
  rw [he, integral_const_mul]
  have h := mul_le_mul_of_nonneg_left
    (PilotFields.pilotMean_centered_sq_le bar hbarMeas hbar hmη hη hmB hcB hlam hbound hsym htest)
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  linarith

end HalfMean

theorem pairNoiseOperator_symmetric (a b) :
    ⟪a, pairNoiseOperator b⟫ = ⟪pairNoiseOperator a, b⟫ := by
  rw [← real_inner_comm _ b, pairNoiseOperator_inner, pairNoiseOperator_inner]
  ring

theorem pairNoiseOperator_measurable_apply [MeasurableSpace W] :
    Measurable fun z : W × PairVector => pairNoiseOperator z.2 := by
  fun_prop

section ActualMean
variable {d : ℕ} (C : ModelConstants d) (θ : RegressionParameter d) (hθ : Admissible C θ)
variable (k : ℕ) (hk : 0 < k) (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (bar : Covariate d × Covariate d → PairVector)
variable (η : Ω → Covariate d × Covariate d → PairVector)
include C hθ

end ActualMean

/-- Primitive measurable and moment conditions of the original two pilots.
No conditional mean, bias, variance, or statistical risk conclusion occurs
among these fields. -/
structure PairPilotMeanConditions {d : ℕ} (θ : RegressionParameter d) (k : ℕ) (hk : 0 < k)
    (μ : Measure Ω) (bar : Covariate d × Covariate d → PairVector)
    (η : Ω → Covariate d × Covariate d → PairVector) (R lam : ℝ) : Prop where
  barMeasurable : Measurable bar
  barBound : ∀ᵐ w ∂regularPairDesignMeasure θ k hk, ‖bar w‖ ≤ R
  noiseMeasurable : Measurable (fun z : Ω × (Covariate d × Covariate d) => η z.1 z.2)
  noiseMemLp : MemLp (fun z : Ω × (Covariate d × Covariate d) => η z.1 z.2) 2
    (μ.prod (regularPairDesignMeasure θ k hk))
  noiseCentered : ∀ᵐ w ∂regularPairDesignMeasure θ k hk, (∫ x, η x w ∂μ) = 0
  lamNonnegative : 0 ≤ lam
  linearTest : ∀ v : (Covariate d × Covariate d) → PairVector,
    MemLp v 2 (regularPairDesignMeasure θ k hk) →
    (∫ x, PilotFields.test (M := regularPairDesignMeasure θ k hk) η v x ^ 2 ∂μ) ≤
      lam * ∫ w, ‖v w‖ ^ 2 ∂regularPairDesignMeasure θ k hk
  scoreConditionalIntegrable : ∀ᵐ x ∂μ.prod μ, Integrable (pairPilotScoreKernel θ k hk bar η x)
    ((observationLaw θ).prod (observationLaw θ))
  noiseConditionalIntegrable : ∀ᵐ x ∂μ.prod μ, Integrable (pairPilotNoiseKernel k hk bar η x)
    ((observationLaw θ).prod (observationLaw θ))

section ConcreteBounds
variable {d : ℕ} (C : ModelConstants d) (θ : RegressionParameter d) (hθ : Admissible C θ)
variable (k : ℕ) (hk : 0 < k) (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (bar : Covariate d × Covariate d → PairVector)
variable (η : Ω → Covariate d × Covariate d → PairVector) (R lam : ℝ)
variable (hp : PairPilotMeanConditions θ k hk μ bar η R lam)
include C hθ hp

theorem pairPilotScoreMean_mean_eq :
    ∫ x, pairPilotScoreMean θ k hk bar η x ∂μ.prod μ =
      1 / 2 * ∫ w, ⟪bar w, boundedPairRegressionOperator C θ w (bar w)⟫
        ∂regularPairDesignMeasure θ k hk := by
  let := regularPairDesignMeasure_isFinite C θ hθ k hk
  have he : pairPilotScoreMean θ k hk bar η =ᵐ[μ.prod μ]
      fun x => 1 / 2 * PilotFields.pilotMean (M := regularPairDesignMeasure θ k hk)
        bar η (boundedPairRegressionOperator C θ) x := by
    filter_upwards [hp.scoreConditionalIntegrable] with x hx
    grind [pairPilotScoreMean_eq_half_pilotMean]
  rw [integral_congr_ae he]
  exact half_pilotMean_mean_eq bar hp.barMeasurable (MemLp.of_bound hp.barMeasurable.aestronglyMeasurable R hp.barBound) hp.noiseMeasurable hp.noiseMemLp hp.noiseCentered
    (boundedPairRegressionOperator_measurable_apply C θ hθ) (by positivity) hp.lamNonnegative
    (boundedPairRegressionOperator_norm_le C θ) (boundedPairRegressionOperator_symmetric C θ) hp.linearTest

/-- The actual conditional numerator-minus-variance-denominator mean has
bias bounded by the squared pointwise deterministic residual. -/
theorem pairPilotScoreMean_bias_le (b)
    (hresidual : ∀ᵐ w ∂regularPairDesignMeasure θ k hk,
      |⟪bar w, pairResponseVector (θ.regression w.1) (θ.regression w.2)⟫| ≤ b) :
    ∫ x, pairPilotScoreMean θ k hk bar η x ∂μ.prod μ ≤ C.densityUpper / 2 * b ^ 2 := by
  let := regularPairDesignMeasure_isFinite C θ hθ k hk
  have hbar : MemLp bar 2 _ :=
    MemLp.of_bound hp.barMeasurable.aestronglyMeasurable R hp.barBound
  have hOp := PilotFields.operatorField_memLp (boundedPairRegressionOperator_measurable_apply C θ hθ)
    (boundedPairRegressionOperator_norm_le C θ) hp.barMeasurable hbar
  have hPoint : (fun w => ⟪bar w, boundedPairRegressionOperator C θ w (bar w)⟫) ≤ᵐ[regularPairDesignMeasure θ k hk]
      fun _ => b ^ 2 := by
    filter_upwards [boundedPairRegressionOperator_eq_ae C θ hθ k hk, hresidual] with w hw hr
    rw [hw, InnerProductSpace.inner_right_rankOne_apply,
      real_inner_comm _ (pairResponseVector _ _)]
    have hSq := pow_le_pow_left₀ (abs_nonneg _) hr 2
    rw [sq_abs] at hSq
    linarith
  have hUpper := integral_mono_ae (PilotFields.inner_integrable hbar hOp) (by fun_prop) hPoint
  simp at hUpper
  rw [pairPilotScoreMean_mean_eq C θ hθ k hk μ bar η R lam hp]
  calc
    _ ≤ _ :=
      by linarith
    _ ≤ 1 / 2 * (C.densityUpper * b ^ 2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (regularPairDesignMeasure_mass_bounds C θ hθ k hk).2 (sq_nonneg b))
      (by norm_num)
    _ = _ := by ring

theorem pairPilotNoiseMean_denominator_lower
    (hfirst : ∀ᵐ w ∂regularPairDesignMeasure θ k hk, bar w 0 = 1) :
    1 / 2 ≤ ∫ x, pairPilotNoiseMean θ k hk bar η x ∂μ.prod μ :=
  by
  let := regularPairDesignMeasure_isFinite C θ hθ k hk
  have hbar : MemLp bar 2 _ :=
    MemLp.of_bound hp.barMeasurable.aestronglyMeasurable R hp.barBound
  have hOp := PilotFields.operatorField_memLp pairNoiseOperator_measurable_apply
    (fun _ => pairNoiseOperator_norm_le) hp.barMeasurable hbar
  have hLow : (regularPairDesignMeasure θ k hk).real univ ≤
      ∫ w, ⟪bar w, pairNoiseOperator (bar w)⟫ ∂regularPairDesignMeasure θ k hk := by
    have h := integral_mono_ae (integrable_const 1) (PilotFields.inner_integrable hbar hOp) (by
      filter_upwards [hfirst] with w hw
      rw [pairNoiseOperator_inner, hw]
      nlinarith)
    simp_all
  rw [(by
    let := regularPairDesignMeasure_isFinite C θ hθ k hk
    have he : pairPilotNoiseMean θ k hk bar η =ᵐ[μ.prod μ]
        fun x => 1 / 2 * PilotFields.pilotMean (M := regularPairDesignMeasure θ k hk)
          bar η (fun _ => pairNoiseOperator) x := by
      filter_upwards [hp.noiseConditionalIntegrable] with x hx
      grind [pairPilotNoiseMean_eq_half_pilotMean]
    rw [integral_congr_ae he, half_pilotMean_mean_eq bar hp.barMeasurable (MemLp.of_bound hp.barMeasurable.aestronglyMeasurable R hp.barBound) hp.noiseMeasurable hp.noiseMemLp hp.noiseCentered
      pairNoiseOperator_measurable_apply (by simp) hp.lamNonnegative
      (fun _ => pairNoiseOperator_norm_le) (fun _ => pairNoiseOperator_symmetric) hp.linearTest]
    simp [pairNoiseOperator_inner, pow_two] : ∫ x, pairPilotNoiseMean θ k hk bar η x ∂μ.prod μ =
    1 / 2 * ∫ w, bar w 0 ^ 2 + bar w 1 ^ 2 ∂regularPairDesignMeasure θ k hk)]
  have hEq : ∫ w, bar w 0 ^ 2 + bar w 1 ^ 2 ∂regularPairDesignMeasure θ k hk =
      ∫ w, ⟪bar w, pairNoiseOperator (bar w)⟫ ∂regularPairDesignMeasure θ k hk := by
    simp [pairNoiseOperator_inner, pow_two]
  linarith [(regularPairDesignMeasure_mass_bounds C θ hθ k hk).1]

/-- Genuine L² integrability and variance of the actual numerator score mean.
The universal pilot tests provide the variance; no fourth pilot moment is used. -/
theorem pairPilotScoreMean_variance_le :
    MemLp (pairPilotScoreMean θ k hk bar η) 2 (μ.prod μ) ∧
      ∫ x, (pairPilotScoreMean θ k hk bar η x -
        ∫ z, pairPilotScoreMean θ k hk bar η z ∂μ.prod μ) ^ 2 ∂μ.prod μ ≤
      3 / 4 * lam * (2 * C.holderBound ^ 2 + 1) ^ 2 *
        (2 * ∫ w, ‖bar w‖ ^ 2 ∂regularPairDesignMeasure θ k hk +
          ∫ z : Ω × Covariate d × Covariate d, ‖η z.1 z.2‖ ^ 2
            ∂μ.prod (regularPairDesignMeasure θ k hk)) := by
  let := regularPairDesignMeasure_isFinite C θ hθ k hk
  exact half_pilotMean_variance_transfer bar hp.barMeasurable (MemLp.of_bound hp.barMeasurable.aestronglyMeasurable R hp.barBound) hp.noiseMeasurable hp.noiseMemLp hp.noiseCentered
    (boundedPairRegressionOperator_measurable_apply C θ hθ) (by positivity) hp.lamNonnegative
    (boundedPairRegressionOperator_norm_le C θ) (boundedPairRegressionOperator_symmetric C θ)
    hp.linearTest _ (by
    filter_upwards [hp.scoreConditionalIntegrable] with x hx
    grind [pairPilotScoreMean_eq_half_pilotMean])

theorem pairPilotNoiseMean_variance_le :
    MemLp (pairPilotNoiseMean θ k hk bar η) 2 (μ.prod μ) ∧
      ∫ x, (pairPilotNoiseMean θ k hk bar η x -
        ∫ z, pairPilotNoiseMean θ k hk bar η z ∂μ.prod μ) ^ 2 ∂μ.prod μ ≤
      3 * lam * (2 * ∫ w, ‖bar w‖ ^ 2 ∂regularPairDesignMeasure θ k hk +
        ∫ z : Ω × Covariate d × Covariate d, ‖η z.1 z.2‖ ^ 2
          ∂μ.prod (regularPairDesignMeasure θ k hk)) := by
  let := regularPairDesignMeasure_isFinite C θ hθ k hk
  have he : pairPilotNoiseMean θ k hk bar η =ᵐ[μ.prod μ]
      fun x => 1 / 2 * PilotFields.pilotMean (M := regularPairDesignMeasure θ k hk)
        bar η (fun _ => pairNoiseOperator) x := by
    filter_upwards [hp.noiseConditionalIntegrable] with x hx
    grind [pairPilotNoiseMean_eq_half_pilotMean]
  obtain ⟨hL2, hVar⟩ := half_pilotMean_variance_transfer bar hp.barMeasurable (MemLp.of_bound hp.barMeasurable.aestronglyMeasurable R hp.barBound)
    hp.noiseMeasurable hp.noiseMemLp hp.noiseCentered pairNoiseOperator_measurable_apply
    (by simp) hp.lamNonnegative (fun _ => pairNoiseOperator_norm_le)
    (fun _ => pairNoiseOperator_symmetric) hp.linearTest _ he
  grind

/-- The genuine conditional score mean is nonnegative because its
deterministic population operator is a positive rank-one form. -/
theorem pairPilotScoreMean_mean_nonneg :
    0 ≤ ∫ x, pairPilotScoreMean θ k hk bar η x ∂μ.prod μ := by
  rw [pairPilotScoreMean_mean_eq C θ hθ k hk μ bar η R lam hp]
  apply mul_nonneg (by norm_num)
  apply integral_nonneg
  intro w
  change 0 ≤ ⟪bar w, InnerProductSpace.rankOne ℝ
    _
    _ _⟫
  rw [InnerProductSpace.inner_right_rankOne_apply,
    real_inner_comm _
      (pairResponseVector _ _)]
  nlinarith

/-- The squared deterministic residual bounds the absolute actual score
mean, with no bias assumption on the pilot law. -/
theorem pairPilotScoreMean_abs_bias_le (b)
    (hresidual : ∀ᵐ w ∂regularPairDesignMeasure θ k hk,
      |⟪bar w, pairResponseVector (θ.regression w.1) (θ.regression w.2)⟫| ≤ b) :
    |∫ x, pairPilotScoreMean θ k hk bar η x ∂μ.prod μ| ≤
      C.densityUpper / 2 * b ^ 2 := by
  rw [abs_of_nonneg (by grind [pairPilotScoreMean_mean_nonneg])]
  grind [pairPilotScoreMean_bias_le]

end ConcreteBounds
end

end NearlyMinimax

namespace NearlyMinimax.PilotFields
section
variable {Ω W H : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
variable {μ : Measure Ω} {M : Measure W} [IsProbabilityMeasure μ] [IsFiniteMeasure M]

theorem memLp_joint_of_uniform_section_energy {η : Ω → W → H}
    (hmη : Measurable fun z : Ω × W => η z.1 z.2)
    (hη : ∀ᵐ w ∂M, MemLp (fun x => η x w) 2 μ)
     (hR : 0 ≤ R) (hE : ∀ᵐ w ∂M, ∫ x, ‖η x w‖ ^ 2 ∂μ ≤ R) :
    MemLp (fun z => η z.1 z.2) 2 (μ.prod M) := by
  apply (memLp_two_iff_integrable_sq_norm hmη.aestronglyMeasurable).2
  have hm : AEStronglyMeasurable (fun z => ‖η z.1 z.2‖ ^ 2) (μ.prod M) :=
    hmη.aestronglyMeasurable.norm.pow 2
  apply (integrable_prod_iff' hm).2
  constructor
  · exact hη.mono fun _ hw => hw.norm.integrable_sq
  · apply (integrable_const R).mono' hm.norm.prod_swap.integral_prod_right'
    filter_upwards [hE] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp_all

theorem joint_energy_le_of_uniform_sections {η : Ω → W → H}
    (hmη : Measurable fun z : Ω × W => η z.1 z.2)
    (hη : ∀ᵐ w ∂M, MemLp (fun x => η x w) 2 μ)
     (hR : 0 ≤ R) (hE : ∀ᵐ w ∂M, ∫ x, ‖η x w‖ ^ 2 ∂μ ≤ R) :
    ∫ z : Ω × W, ‖η z.1 z.2‖ ^ 2 ∂μ.prod M ≤ R * M.real Set.univ := by
  have hi := (memLp_joint_of_uniform_section_energy hmη hη hR hE).norm.integrable_sq
  rw [integral_prod_symm _ hi]
  apply (integral_mono_ae hi.integral_prod_right (integrable_const R) hE).trans_eq
  simp [mul_comm]
end

theorem pilot_coefficient_memLp_two [MeasurableSpace Ω]
    [NormedAddCommGroup H] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (u : H) (hη : MemLp η 2 μ) :
    MemLp (fun x => u + η x) 2 μ := (memLp_const u).add hη

theorem pilot_coefficient_second_moment_le [MeasurableSpace Ω]
    [NormedAddCommGroup H] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (u : H) (hη : MemLp η 2 μ)
    (hC : 0 ≤ C) (hu : ‖u‖ ≤ C) (hE : ∫ x, ‖η x‖ ^ 2 ∂μ ≤ R) :
    ∫ x, ‖u + η x‖ ^ 2 ∂μ ≤ 2 * C ^ 2 + 2 * R := by
  have hηi := hη.norm.integrable_sq
  calc
    _ ≤ _ := integral_mono (pilot_coefficient_memLp_two u hη).norm.integrable_sq (by fun_prop)
        fun x => (by
          have h := pow_le_pow_left₀ (by simp) (norm_add_le u (η x)) 2
          nlinarith [sq_nonneg (‖u‖ - ‖(η x)‖)] : ‖u + (η x)‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖(η x)‖ ^ 2)
    _ = 2 * ‖u‖ ^ 2 + 2 * ∫ x, ‖η x‖ ^ 2 ∂μ := by
      rw [integral_add (integrable_const _) (hηi.const_mul 2), integral_const, integral_const_mul]
      simp
    _ ≤ _ := by
      gcongr

end NearlyMinimax.PilotFields

namespace NearlyMinimax.PairUStatistic
section
variable {P Ω E : Type*} [MeasurableSpace P] [MeasurableSpace Ω] [MeasurableSpace E]
variable {π : Measure P} {ν : Measure Ω} {μ : Measure E}
  [IsProbabilityMeasure π] [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

theorem fieldPairAverage_memLp (weight)
    (hG : MemLp (fun z => G z.1 z.2) 2 (π.prod (μ.prod μ)))
    (X) (hind : iIndepFun X ν)
    (hX : ∀ i, MeasurePreserving (X i) ν μ) :
    MemLp (fieldPairAverage n weight G X) 2 (π.prod ν) := by
  unfold fieldPairAverage
  simp only [pairAverage_eq_orderedPairs]
  apply MemLp.const_mul
  apply memLp_finsetSum
  intro p hp
  have hij := (Finset.mem_filter.mp hp).2
  exact (((hG.add (hG.comp_measurePreserving ((MeasurePreserving.id π).prod Measure.measurePreserving_swap))).const_mul _)).comp_measurePreserving ((MeasurePreserving.id π).prod (pair_measurePreserving X hind hX hij))
end

end NearlyMinimax.PairUStatistic

namespace NearlyMinimax
section
set_option synthInstance.maxHeartbeats 200000
theorem regularPairDesignMeasure_ae_of_supported
    (θ k hk)
    {P : Covariate d × Covariate d → Prop}
    (hp : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
      sameLabelKernel (regularGridCell k hk) w ≠ 0 → P w) :
    ∀ᵐ w ∂regularPairDesignMeasure θ k hk, P w := by
  apply Measure.ae_smul_measure
  apply (ae_restrict_iff' (measurableSet_eq_fun
    ((regular_grid_cell_measurable k hk).comp measurable_fst)
    ((regular_grid_cell_measurable k hk).comp measurable_snd))).2
  grind [sameLabelKernel]

structure PairPilotAssumptions {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (θ : RegressionParameter d) (k : ℕ) (hk : 0 < k) (μ : Measure Ω)
    (bar : Covariate d × Covariate d → PairVector)
    (η : Ω → Covariate d × Covariate d → PairVector) (Cp W lam : ℝ) : Prop where
  constantNonnegative : 0 ≤ Cp
  budgetNonnegative : 0 ≤ W
  barMeasurable : Measurable bar
  noiseMeasurable : Measurable (fun z : Ω × (Covariate d × Covariate d) => η z.1 z.2)
  barBound : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
    sameLabelKernel (regularGridCell k hk) w ≠ 0 → ‖bar w‖ ≤ Cp
  noiseSection : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
    sameLabelKernel (regularGridCell k hk) w ≠ 0 → MemLp (fun x => η x w) 2 μ
  noiseEnergy : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
    sameLabelKernel (regularGridCell k hk) w ≠ 0 → (∫ x, ‖η x w‖ ^ 2 ∂μ) ≤ Cp * W
  noiseCentered : ∀ᵐ w ∂regularPairDesignMeasure θ k hk, (∫ x, η x w ∂μ) = 0
  lamNonnegative : 0 ≤ lam
  linearTest : ∀ v : (Covariate d × Covariate d) → PairVector,
    MemLp v 2 (regularPairDesignMeasure θ k hk) →
    (∫ x, PilotFields.test (M := regularPairDesignMeasure θ k hk) η v x ^ 2 ∂μ) ≤
      lam * ∫ w, ‖v w‖ ^ 2 ∂regularPairDesignMeasure θ k hk

section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {d : ℕ} (C : ModelConstants d) (θ : RegressionParameter d) (hθ : Admissible C θ)
variable (k : ℕ) (hk : 0 < k)
variable (bar : Covariate d × Covariate d → PairVector)
variable (η : Ω → Covariate d × Covariate d → PairVector) (Cp W lam : ℝ)
variable (hp : PairPilotAssumptions θ k hk μ bar η Cp W lam)
include hp

theorem pairPilotCoefficient_measurable :
    Measurable fun z : Ω × Covariate d × Covariate d => pairPilotCoefficient bar η z.1 z.2 :=
  (hp.barMeasurable.comp measurable_snd).add hp.noiseMeasurable

theorem pairPilotCoefficient_sections :
    ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
      sameLabelKernel (regularGridCell k hk) w ≠ 0 →
        MemLp (fun x => pairPilotCoefficient bar η x w) 2 μ := by
  filter_upwards [hp.noiseSection] with w hw hs
  exact PilotFields.pilot_coefficient_memLp_two _ (hw hs)

theorem pairPilotCoefficient_energy :
    ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
      sameLabelKernel (regularGridCell k hk) w ≠ 0 →
        ∫ x, ‖pairPilotCoefficient bar η x w‖ ^ 2 ∂μ ≤ 2 * Cp ^ 2 + 2 * Cp * W := by
  filter_upwards [hp.noiseSection, hp.barBound, hp.noiseEnergy] with w hs hb he hq
  simpa [pairPilotCoefficient, mul_assoc] using
    PilotFields.pilot_coefficient_second_moment_le _ (hs hq)
      hp.constantNonnegative (hb hq) (he hq)

include C hθ

theorem pairPilotScoreKernel_memLp :
    MemLp (fun z =>
      pairPilotScoreKernel θ k hk bar η z.1 z.2) 2
      ((μ.prod μ).prod ((observationLaw θ).prod (observationLaw θ))) := rawModelPairScore_memLp μ C θ hθ k hk
    (by grind [pairPilotCoefficient_measurable])
    (by grind [pairPilotCoefficient_sections])
    (by nlinarith [mul_nonneg hp.constantNonnegative hp.budgetNonnegative] : 0 ≤ 2 * Cp ^ 2 + 2 * Cp * W)
    (by grind [pairPilotCoefficient_energy])

theorem pairPilotNoiseKernel_memLp :
    MemLp (fun z =>
      pairPilotNoiseKernel k hk bar η z.1 z.2) 2
      ((μ.prod μ).prod ((observationLaw θ).prod (observationLaw θ))) := rawModelPairNoise_memLp μ C θ hθ k hk
    (by grind [pairPilotCoefficient_measurable])
    (by grind [pairPilotCoefficient_sections])
    (by nlinarith [mul_nonneg hp.constantNonnegative hp.budgetNonnegative] : 0 ≤ 2 * Cp ^ 2 + 2 * Cp * W)
    (by grind [pairPilotCoefficient_energy])

theorem pairPilotAssumptions_meanConditions :
    PairPilotMeanConditions θ k hk μ bar η Cp lam := by
  let := regularPairDesignMeasure_isFinite C θ hθ k hk
  let := observationLaw_isProbability C θ hθ
  exact ⟨hp.barMeasurable, regularPairDesignMeasure_ae_of_supported θ k hk hp.barBound,
    hp.noiseMeasurable, PilotFields.memLp_joint_of_uniform_section_energy hp.noiseMeasurable (regularPairDesignMeasure_ae_of_supported θ k hk hp.noiseSection)
      (mul_nonneg hp.constantNonnegative hp.budgetNonnegative) (regularPairDesignMeasure_ae_of_supported θ k hk hp.noiseEnergy), hp.noiseCentered, hp.lamNonnegative, hp.linearTest, ((pairPilotScoreKernel_memLp μ C θ hθ k hk bar η Cp W lam hp).integrable
      (by simp)).prod_right_ae, ((pairPilotNoiseKernel_memLp μ C θ hθ k hk bar η Cp W lam hp).integrable
      (by simp)).prod_right_ae⟩

theorem pairPilotScoreKernel_energy_le :
    ∫ z : (Ω × Ω) × Observation d × Observation d,
      pairPilotScoreKernel θ k hk bar η z.1 z.2 ^ 2
      ∂(μ.prod μ).prod ((observationLaw θ).prod (observationLaw θ)) ≤
      (2 * Cp ^ 2 + 2 * Cp * W) ^ 2 *
        (responseOperatorEnergyBound C * (C.densityUpper / k ^ d)) := rawModelPairScore_energy_le μ C θ hθ k hk
    (by grind [pairPilotCoefficient_measurable])
    (by grind [pairPilotCoefficient_sections])
    (by nlinarith [mul_nonneg hp.constantNonnegative hp.budgetNonnegative])
    (by grind [pairPilotCoefficient_energy])

theorem pairPilotNoiseKernel_energy_le :
    ∫ z : (Ω × Ω) × Observation d × Observation d,
      pairPilotNoiseKernel k hk bar η z.1 z.2 ^ 2
      ∂(μ.prod μ).prod ((observationLaw θ).prod (observationLaw θ)) ≤
      (2 * Cp ^ 2 + 2 * Cp * W) ^ 2 * (4 * (C.densityUpper / k ^ d)) := rawModelPairNoise_energy_le μ C θ hθ k hk
    (by grind [pairPilotCoefficient_measurable])
    (by grind [pairPilotCoefficient_sections])
    (by nlinarith [mul_nonneg hp.constantNonnegative hp.budgetNonnegative])
    (by grind [pairPilotCoefficient_energy])

end
end

theorem dyadicPopulationCoefficients_first (C θ J m) (w : Covariate d × Covariate d) :
    dyadicPopulationCoefficients C θ J m w 0 = 1 := by
  rfl

theorem regularPairDesignMeasure_dyadic_cell_ae (θ : RegressionParameter d) (J) :
    ∀ᵐ w ∂regularPairDesignMeasure θ (2 ^ J) (by positivity),
      w.2 ∈ dyadicPilotCell J w.1 := by
  apply regularPairDesignMeasure_ae_of_supported
  filter_upwards [] with w hw
  change regularGridCell _ (by positivity) w.2 =
    regularGridCell _ (by positivity) w.1
  grind [sameLabelKernel]

section
open Matrix
open scoped Matrix.Norms.L2Operator

theorem uniform_domain_admissible_dyadicPopulationResidual_bound (C)
    (hs : 1 < C.smoothness) :
    ∃ E, 0 < E ∧ ∀ Udom, ∀ θ, Admissible (C.withDomain Udom) θ →
      ∀ J, ∀ m, ∀ x ∈ unitCube d, ∀ y ∈ unitCube d,
      y ∈ dyadicPilotCell J x →
        |dyadicPopulationResidual C θ J m x y| ≤
          E * euclideanNorm (y - x) * dyadicPopulationBiasBudget C J m := by
  let := anchoredIndex_nonempty_of_one_lt_smoothness C hs
  obtain ⟨A, hA, hfit⟩ := (by
    obtain ⟨E, hE, hfit⟩ := (by
      obtain ⟨D, hD, hpoint⟩ := anchoredPopulationFit_pointwise_error (d := d) (ℓ := C.order)
        C.densityLower C.densityUpper C.densityLower_pos (by linarith [C.one_lt_densityUpper])
      let T := d ^ C.order * (2 * C.holderBound) / C.order.factorial
      have hT : 0 ≤ T := div_nonneg (mul_nonneg (by simp)
        (mul_nonneg (by norm_num) C.holderBound_pos.le)) (Nat.cast_nonneg _)
      let E := max 1 (T * max 1 (Real.sqrt d ^ C.smoothness) + D * (taylorErrorFactor C * C.holderBound))
      refine ⟨E, by positivity, ?_⟩
      intro Udom θ hθ j x hx w hw
      obtain ⟨c, hc⟩ := admissible_dyadic_taylor_family _ θ hθ x hx
      let R := taylorErrorFactor C * C.holderBound * (2 ^ j)⁻¹ ^ C.smoothness
      have hR : 0 ≤ R := mul_nonneg (mul_nonneg (taylorErrorFactor_pos C).le C.holderBound_pos.le)
        (by positivity)
      have hu : dyadicNormalizedAnchor j x ∈ unitCube d := gridNormalizedAnchor_mem_cube _ _ x hx
      have hp := hpoint _ hu _ _ (dyadicNormalizedDensity_measurable _ θ hθ j x)
        (dyadicNormalizedDensity_bounds _ θ hθ j x) (dyadicRegressionDifference_continuousOn _ θ hθ j x)
        _ R hR (fun v hv => (hc j v hv).1) w hw
      rw [dyadicPopulationFit_eq_normalized _ θ hθ]
      apply hp.trans
      have hrad : euclideanNorm (w - dyadicNormalizedAnchor j x) ≤ Real.sqrt d := by
        have h := euclideanNorm_le_coordinate_radius (w - dyadicNormalizedAnchor j x) 1 (by norm_num)
          fun i => by
            simpa using abs_le.mpr ⟨by linarith [(hw i).1, (hu i).2], by linarith [(hw i).2, (hu i).1]⟩
        linarith
      have hs : 1 ≤ C.smoothness := by
        obtain ⟨γ⟩ := (inferInstance : Nonempty (AnchoredIndex d C.order))
        have ho := γ.property.1.trans_le γ.property.2
        have hor : (1 : ℝ) ≤ C.order := by exact_mod_cast ho
        exact hor.trans C.order_lt.le
      have hr0 : 0 ≤ euclideanNorm (w - dyadicNormalizedAnchor j x) := by unfold euclideanNorm; positivity
      have hpow := bounded_rpow_le_linear _ _ _ hr0 hrad hs
      calc
        _ ≤ T * (2 ^ j)⁻¹ ^ C.smoothness *
            euclideanNorm _ ^ C.smoothness +
            D * R * euclideanNorm _ := add_le_add (hc j w hw).2 le_rfl
        _ ≤ T * (2 ^ j)⁻¹ ^ C.smoothness *
            (max 1 _ * euclideanNorm _) +
            D * R * euclideanNorm _ := by gcongr
        _ = (T * max 1 _ + D * (taylorErrorFactor C * C.holderBound)) *
            (2 ^ j)⁻¹ ^ C.smoothness * euclideanNorm _ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (by positivity)) hr0 : ∃ E, 0 < E ∧ ∀ Udom, ∀ θ, Admissible (C.withDomain Udom) θ →
      ∀ j, ∀ x ∈ unitCube d, ∀ w ∈ unitCube d,
      |dyadicRegressionDifference θ j x w - anchoredFitPolynomial (dyadicNormalizedAnchor j x)
        (dyadicPopulationFit (ℓ := C.order) θ j x) w| ≤
          E * (2 ^ j)⁻¹ ^ C.smoothness * euclideanNorm (w - dyadicNormalizedAnchor j x))
    refine ⟨E, hE, ?_⟩
    intro Udom θ hθ j x hx y hy hcell
    have hw : dyadicNormalizedAnchor j y ∈ unitCube d := gridNormalizedAnchor_mem_cube _ _ y hy
    have he := dyadicCellAffine_same_cell j x y hcell
    have h := hfit Udom θ hθ j x hx _ hw
    rw [(by
      have he := dyadicCellAffine_same_cell j x y hcell
      unfold anchoredFitPolynomial dotProduct
      congr with γ
      have h := dyadicAnchoredFeature_affine j x (dyadicNormalizedAnchor j y) γ
      grind [dyadicCellAffine, dyadicNormalizedAnchor] : anchoredFitPolynomial (dyadicNormalizedAnchor j x) (dyadicPopulationFit θ j x) (dyadicNormalizedAnchor j y) =
      dyadicAnchoredFeature j x y ⬝ᵥ (dyadicPopulationFit θ j x))] at h
    unfold dyadicRegressionDifference at h
    rw [he] at h
    apply h.trans_eq
    have hd := dyadicCellAffine_euclidean_distance j x (dyadicNormalizedAnchor j y)
    rw [he] at hd
    rw [mul_assoc, positive_rpow_times_distance _ _ _ (by positivity), ← hd]
    ring : ∃ E, 0 < E ∧ ∀ Udom, ∀ θ, Admissible (C.withDomain Udom) θ →
    ∀ j, ∀ x ∈ unitCube d, ∀ y ∈ unitCube d, y ∈ dyadicPilotCell j x →
    |θ.regression y - θ.regression x - dyadicAnchoredFeature j x y ⬝ᵥ dyadicPopulationFit (ℓ := C.order) θ j x| ≤
      E * euclideanNorm (y - x) * (2 ^ j)⁻¹ ^ (C.smoothness - 1))
  obtain ⟨B, hB, hpoly⟩ := (by
    obtain ⟨B, hB, herror⟩ := (by
      obtain ⟨χ, hχ, hcond⟩ := anchoredFinSimilarityUnit_uniform_condition (d := d) (ℓ := C.order)
      obtain ⟨D, hD, hinc⟩ := (by
        obtain ⟨E0, hE0, hroot⟩ := (by
          obtain ⟨D, hD, hfit⟩ := anchoredPopulationFit_coefficient_error (d := d) (ℓ := C.order)
            C.densityLower C.densityUpper C.densityLower_pos (by linarith [C.one_lt_densityUpper])
          let E := max 1 (D * (2 * C.holderBound))
          refine ⟨E, by positivity, ?_⟩
          intro Udom θ hθ x hx
          have hres : ∀ w ∈ unitCube d, |dyadicRegressionDifference θ 0 x w -
              anchoredFitPolynomial (dyadicNormalizedAnchor 0 x) (0 : AnchoredIndex d C.order → ℝ) w| ≤
                2 * C.holderBound := by
            intro w hw
            simp [anchoredFitPolynomial]
            exact (abs_sub _ _).trans (by
              have ha := admissible_regression_value_bound _ θ hθ _ (dyadicCellAffine_mem_cube 0 x w hw)
              have hb := admissible_regression_value_bound _ θ hθ x hx
              grind [ModelConstants.withDomain])
          have h := hfit _ (gridNormalizedAnchor_mem_cube _ (by positivity) x hx) _ _
            (dyadicNormalizedDensity_measurable _ θ hθ 0 x) (dyadicNormalizedDensity_bounds _ θ hθ 0 x)
            (dyadicRegressionDifference_continuousOn _ θ hθ 0 x) 0 (2 * C.holderBound)
            (mul_nonneg (by norm_num) C.holderBound_pos.le) hres
          change ‖(EuclideanSpace.equiv _ ℝ).symm (dyadicPopulationFit θ 0 x)‖ ≤ E
          rw [dyadicPopulationFit_eq_normalized _ θ hθ]
          grind [dyadicNormalizedAnchor] : ∃ E, 0 < E ∧ ∀ Udom, ∀ θ, Admissible (C.withDomain Udom) θ →
          ∀ x ∈ unitCube d,
          ‖(EuclideanSpace.equiv (AnchoredIndex d C.order) ℝ).symm (dyadicPopulationIncrement θ x 0)‖ ≤ E)
        obtain ⟨E1, hE1, hsucc⟩ := (by
          obtain ⟨D, hD, hcoeff⟩ := (by
            obtain ⟨D, hD, hfit⟩ := anchoredPopulationFit_coefficient_error (d := d) (ℓ := C.order)
              C.densityLower C.densityUpper C.densityLower_pos (by linarith [C.one_lt_densityUpper])
            refine ⟨max 1 (D * (taylorErrorFactor C * C.holderBound)), by positivity, ?_⟩
            intro Udom θ hθ x hx
            obtain ⟨c, hc⟩ := admissible_dyadic_taylor_family _ θ hθ x hx
            refine ⟨c, ?_⟩
            intro j
            let R := taylorErrorFactor C * C.holderBound * (2 ^ j)⁻¹ ^ C.smoothness
            have hR : 0 ≤ R := mul_nonneg (mul_nonneg (taylorErrorFactor_pos C).le C.holderBound_pos.le)
              (by positivity)
            rw [dyadicPopulationFit_eq_normalized _ θ hθ]
            apply (hfit _ (gridNormalizedAnchor_mem_cube _ _ x hx)
              _ _ (dyadicNormalizedDensity_measurable _ θ hθ j x) (dyadicNormalizedDensity_bounds _ θ hθ j x)
              (dyadicRegressionDifference_continuousOn _ θ hθ j x) _
              R hR fun w hw => (hc j w hw).1).trans
            calc
              _ = _ := by ring
              _ ≤ _ :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity) : ∃ D, 0 < D ∧ ∀ Udom, ∀ θ, Admissible (C.withDomain Udom) θ →
            ∀ x ∈ unitCube d, ∃ c, ∀ j,
            ‖(EuclideanSpace.equiv (AnchoredIndex d C.order) ℝ).symm
              (dyadicPopulationFit θ j x - dyadicTaylorCoefficients c j)‖ ≤
                D * (2 ^ j)⁻¹ ^ C.smoothness)
          refine ⟨D * (1 + 1 / 2 * 2 ^ C.smoothness), by positivity, ?_⟩
          intro Udom θ hθ x hx j
          obtain ⟨c, hc⟩ := hcoeff Udom θ hθ x hx
          rw [(by
            rw [dyadicTaylorCoefficients_succ, Matrix.mulVec_sub]
            unfold dyadicPopulationIncrement anchoredIncrement
            abel : dyadicPopulationIncrement θ x (j + 1) =
            dyadicPopulationFit θ (j + 1) x - dyadicTaylorCoefficients c (j + 1) -
              anchoredTransport d C.order *ᵥ (dyadicPopulationFit θ j x - dyadicTaylorCoefficients c j))]
          apply (norm_sub_le
              _
              ((EuclideanSpace.equiv _ ℝ).symm _)).trans
          have ht := anchoredTransport_euclidean_norm ((fun i => dyadicPopulationFit θ i x - dyadicTaylorCoefficients c i) j)
          apply (add_le_add (hc _) (ht.trans (mul_le_mul_of_nonneg_left (hc j) (by simp)))).trans_eq
          rw [(by ring : (2 ^ j)⁻¹ = 2 * ((2 : ℝ) ^ (j + 1))⁻¹), Real.mul_rpow (by norm_num) (by positivity)]
          ring : ∃ E, 0 < E ∧ ∀ Udom, ∀ θ, Admissible (C.withDomain Udom) θ →
          ∀ x ∈ unitCube d, ∀ j,
          ‖(EuclideanSpace.equiv (AnchoredIndex d C.order) ℝ).symm (dyadicPopulationIncrement θ x (j + 1))‖ ≤
            E * (2 ^ (j + 1))⁻¹ ^ C.smoothness)
        refine ⟨max E0 E1, by positivity, ?_⟩
        intro Udom θ hθ x hx j
        cases j with
        | zero => simpa using (hroot Udom θ hθ x hx).trans (le_max_left E0 E1)
        | succ j =>
          exact (hsucc Udom θ hθ x hx j).trans
            (mul_le_mul_of_nonneg_right (by simp) (by positivity)) : ∃ E, 0 < E ∧ ∀ Udom, ∀ θ, Admissible (C.withDomain Udom) θ →
        ∀ x ∈ unitCube d, ∀ j,
        ‖(EuclideanSpace.equiv (AnchoredIndex d C.order) ℝ).symm (dyadicPopulationIncrement θ x j)‖ ≤
          E * (2 ^ j)⁻¹ ^ C.smoothness)
      let E₀ := χ ^ 2 * C.densityUpper ^ (anchoredDimension d C.order + 1) *
        parentInverseErrorConstant C.densityLower C.densityUpper (anchoredDimension d C.order)
      refine ⟨max 1 (E₀ * D), by positivity, ?_⟩
      intro Udom θ hθ j x hx m
      let u := dyadicNormalizedAnchor j x
      let v := dyadicNormalizedAnchor (j - 1) x
      let p := dyadicNormalizedDensity θ j x
      let q := if j = 0 then fun _ => 1 else dyadicNormalizedDensity θ (j - 1) x
      let U := dyadicFinPilotMoments (ℓ := C.order) θ j x
      let V := if j = 0 then 0 else dyadicFinPilotMoments (ℓ := C.order) θ (j - 1) x
      have hparent : anchoredFinNormalizedGram (ℓ := C.order) v q =
          if j = 0 then 1 else dyadicFinPilotGram θ (j - 1) x := by
        by_cases hj : j = 0
        · simp [q, hj, anchoredFinNormalizedGram_one]
        · simp [q, hj]
          exact (dyadicFinPilotGram_eq_normalized _ θ hθ _ x).symm
      have hactual : (anchoredFinNormalizedGram u p)⁻¹ *ᵥ
          (U false - θ.regression x • U true) - anchoredFinTransport d C.order *ᵥ
            (anchoredFinNormalizedGram v q)⁻¹ *ᵥ (V false - θ.regression x • V true) =
            anchoredFinVector (dyadicPopulationIncrement θ x j) := by
        rw [hparent, ← dyadicFinPilotGram_eq_normalized _ θ hθ j x]
        exact dyadicFinite_increment_eq_actual _ θ hθ j x hx
      have hsmall : ‖(EuclideanSpace.equiv (Fin (anchoredDimension d C.order)) ℝ).symm
          ((anchoredFinNormalizedGram u p)⁻¹ *ᵥ (U false - θ.regression x • U true) -
            anchoredFinTransport d C.order *ᵥ
              ((anchoredFinNormalizedGram v q)⁻¹ *ᵥ (V false - θ.regression x • V true)))‖ ≤
          D * (((2 : ℝ) ^ j)⁻¹) ^ C.smoothness := by
        rw [hactual, anchoredFinVector_norm]
        grind
      have he := anchoredNormalized_increment_error u v p q
        (dyadicNormalizedDensity_measurable _ θ hθ j x) (by
        by_cases hj : j = 0
        · measurability
        · simpa [q, hj] using dyadicNormalizedDensity_measurable _ θ hθ _ x)
        C.densityLower C.densityUpper χ _
        C.densityLower_pos (C.densityLower_lt_one.trans C.one_lt_densityUpper)
        (dyadicNormalizedDensity_bounds _ θ hθ j x) (by
        by_cases hj : j = 0
        · exact Filter.Eventually.of_forall (by grind [ModelConstants.withDomain])
        · simpa [q, hj, ModelConstants.withDomain] using dyadicNormalizedDensity_bounds _ θ hθ _ x)
        (hcond u (gridNormalizedAnchor_mem_cube _ _ x hx))
        U V _ _ hsmall m
      rw [hactual] at he
      have hval : dyadicIncrementRawMean θ j x = fun a =>
          incrementValuation (anchoredFinNormalizedGram u p) (anchoredFinNormalizedGram v q) U V
            ((Fintype.equivFin _).symm a) := by
        rw [dyadicIncrementRawMean_eq_population _ θ hθ j x hx]
        have hcurrent : anchoredFinNormalizedGram (ℓ := C.order) u p = dyadicFinPilotGram θ j x :=
          (dyadicFinPilotGram_eq_normalized _ θ hθ j x).symm
        simp [hparent, hcurrent]
        rfl
      rw [hval, incrementFinVector_eval_population]
      calc
        _ ≤ _ := he
        _ = E₀ * D * (2 ^ j)⁻¹ ^ C.smoothness * (m + 1 : ℕ) ^ anchoredDimension d C.order *
            Real.exp _ := by ring
        _ ≤ _ := by
          gcongr
          exact le_max_right _ _ : ∃ E, 0 < E ∧ ∀ Udom, ∀ θ, Admissible (C.withDomain Udom) θ →
      ∀ j, ∀ x ∈ unitCube d, ∀ m,
      ‖(EuclideanSpace.equiv _ ℝ).symm
        (incrementFinVector _ C.densityLower C.densityUpper
          (anchoredFinTransport d C.order) (θ.regression x) m (dyadicIncrementRawMean θ j x) -
            anchoredFinVector (dyadicPopulationIncrement θ x j))‖ ≤
        E * (2 ^ j)⁻¹ ^ C.smoothness * (m + 1 : ℕ) ^ anchoredDimension d C.order *
          Real.exp (-m * exteriorTau ((C.densityLower + C.densityUpper) / (C.densityUpper - C.densityLower))))
    let E := max 1 (B * anchoredDimension d C.order)
    refine ⟨E, by positivity, ?_⟩
    intro Udom θ hθ j x hx y hy hcell m
    have hnorm := herror Udom θ hθ j x hx m
    rw [exteriorTau_sqrt_ratio C.densityLower C.densityUpper C.densityLower_pos
      (C.densityLower_lt_one.trans C.one_lt_densityUpper)] at hnorm
    change ‖(EuclideanSpace.equiv _ ℝ).symm
      _‖ ≤
      B * (2 ^ j)⁻¹ ^ C.smoothness * (m + 1 : ℕ) ^ anchoredDimension d C.order *
        Real.exp _ at hnorm
    rw [← dyadicPilotRow_dot_coefficients, ← dotProduct_sub]
    apply (finite_row_abs_dot_le_euclidean_norm _ _).trans
    have hr := dyadicPilotRow_sum_abs_le_distance (ℓ := C.order) j x y hx hy hcell
    have hd : 0 ≤ euclideanNorm (y - x) := by unfold euclideanNorm; positivity
    calc
      _ ≤ anchoredDimension d C.order * 2 ^ j * euclideanNorm _ *
          (B * (2 ^ j)⁻¹ ^ C.smoothness * (m + 1 : ℕ) ^ anchoredDimension d C.order *
            Real.exp (-(m : ℝ) * paperTau C)) := mul_le_mul hr hnorm (norm_nonneg _) (by positivity)
      _ = B * anchoredDimension d C.order * euclideanNorm _ *
          (2 ^ j * (2 ^ j)⁻¹ ^ C.smoothness) *
            (m + 1 : ℕ) ^ anchoredDimension d C.order * Real.exp _ := by ring
      _ = _ := by
        rw [(by simpa [mul_comm] using positive_rpow_times_distance (2 ^ j)⁻¹ C.smoothness (2 ^ j) (by positivity) : 2 ^ j * (2 ^ j)⁻¹ ^ C.smoothness = ((2 : ℝ) ^ j)⁻¹ ^ (C.smoothness - 1))]
      _ ≤ _ := by
        gcongr
        exact le_max_right _ _ : ∃ E, 0 < E ∧ ∀ Udom, ∀ θ, Admissible (C.withDomain Udom) θ →
    ∀ j, ∀ x ∈ unitCube d, ∀ y ∈ unitCube d, y ∈ dyadicPilotCell j x → ∀ m,
    |dyadicPilotRow j x y ⬝ᵥ dyadicPopulationPolynomial C θ j x (θ.regression x) m -
      dyadicAnchoredFeature j x y ⬝ᵥ dyadicPopulationIncrement (ℓ := C.order) θ x j| ≤
    E * euclideanNorm (y - x) * (2 ^ j)⁻¹ ^ (C.smoothness - 1) *
      (m + 1 : ℕ) ^ anchoredDimension d C.order * Real.exp (-m * paperTau C))
  let E := max A B
  refine ⟨E, by positivity, ?_⟩
  intro Udom θ hθ J m x hx y hy hcell
  have hd : 0 ≤ euclideanNorm (y - x) := by unfold euclideanNorm; positivity
  have heq : dyadicPopulationResidual C θ J m x y =
      θ.regression y - θ.regression x - dyadicAnchoredFeature J x y ⬝ᵥ dyadicPopulationFit (ℓ := C.order) θ J x +
      ∑ j ∈ Finset.range (J + 1), (dyadicAnchoredFeature j x y ⬝ᵥ dyadicPopulationIncrement (ℓ := C.order) θ x j -
        dyadicPilotRow j x y ⬝ᵥ dyadicPopulationPolynomial C θ j x (θ.regression x) (m j)) := by
    rw [dyadicPopulationIncrement_telescope, Finset.sum_sub_distrib]
    unfold dyadicPopulationResidual
    ring
  rw [heq]
  apply (abs_add_le _ _).trans
  apply (add_le_add (hfit Udom θ hθ J x hx y hy hcell) (Finset.abs_sum_le_sum_abs _ _)).trans
  calc
    _ ≤ A * euclideanNorm (y - x) * (((2 : ℝ) ^ J)⁻¹) ^ (C.smoothness - 1) +
        ∑ j ∈ Finset.range (J + 1), B * euclideanNorm (y - x) *
          (((2 : ℝ) ^ j)⁻¹) ^ (C.smoothness - 1) * ((m j + 1 : ℕ) : ℝ) ^ anchoredDimension d C.order *
            Real.exp (-(m j : ℝ) * paperTau C) := by
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_sub_comm]
      exact hpoly Udom θ hθ j x hx y hy
        (dyadicPilotCell_subset_coarser j J (by grind) x hcell) (m j)
    _ ≤ E * euclideanNorm (y - x) * (((2 : ℝ) ^ J)⁻¹) ^ (C.smoothness - 1) +
        ∑ j ∈ Finset.range (J + 1), E * euclideanNorm (y - x) *
          (((2 : ℝ) ^ j)⁻¹) ^ (C.smoothness - 1) * ((m j + 1 : ℕ) : ℝ) ^ anchoredDimension d C.order *
            Real.exp (-(m j : ℝ) * paperTau C) := by
      apply add_le_add
      · gcongr
        grind
      · apply Finset.sum_le_sum
        intro j _
        gcongr
        grind
    _ = E * euclideanNorm (y - x) * dyadicPopulationBiasBudget C J m := by
      unfold dyadicPopulationBiasBudget
      rw [mul_add, Finset.mul_sum]
      grind

theorem uniform_domain_admissible_dyadicPopulationCoefficients_uniform_bound (C)
    (hs : 1 < C.smoothness) :
    ∃ Cp, 0 < Cp ∧ ∀ Udom, ∀ θ, Admissible (C.withDomain Udom) θ →
      ∀ J, ∀ m, ∀ x ∈ unitCube d, ∀ y ∈ unitCube d,
      y ∈ dyadicPilotCell J x → ‖dyadicPopulationCoefficients C θ J m (x, y)‖ ≤ Cp := by
  obtain ⟨R, hR, hb⟩ := (by
    obtain ⟨B, hB, hb⟩ := (by
      let := anchoredIndex_nonempty_of_one_lt_smoothness C hs
      obtain ⟨B, hB, hb⟩ := (by
        obtain ⟨W, hW, hmom⟩ := uniform_domain_admissible_dyadicFinPilotMoments_uniform_bound C
        obtain ⟨B, A, hB, hA, hder⟩ := anchored_population_inverse_derivatives
          (d := d) (ℓ := C.order) C.densityLower C.densityUpper W 1 C.densityLower_pos
          (C.densityLower_lt_one.trans C.one_lt_densityUpper) hW.le zero_le_one
        refine ⟨B, hB, ?_⟩
        intro Udom θ hθ j x hx y hy m
        let q := if j = 0 then fun _ => 1 else dyadicNormalizedDensity θ (j - 1) x
        have hqm : Measurable q := by
          by_cases hj : j = 0
          · simpa [q, hj] using measurable_const
          · simpa [q, hj] using dyadicNormalizedDensity_measurable _ θ hθ _ x
        have hV (t : Bool) : ‖(if j = 0 then (0 : Bool → Fin (anchoredDimension d C.order) → ℝ)
            else dyadicFinPilotMoments θ (j - 1) x) t‖ ≤ W := by
          by_cases hj : j = 0
          · simpa [hj] using hW.le
          grind
        have hd := hder (dyadicNormalizedAnchor j x) (dyadicNormalizedAnchor _ x)
          (gridNormalizedAnchor_mem_cube _ _ x hx)
          (gridNormalizedAnchor_mem_cube (2 ^ (j - 1)) _ x hx)
          _ q
          (dyadicNormalizedDensity_measurable _ θ hθ j x) hqm
          (dyadicNormalizedDensity_bounds _ θ hθ j x) (by
          by_cases hj : j = 0
          · exact Filter.Eventually.of_forall (by grind [ModelConstants.withDomain])
          · simpa [q, hj, ModelConstants.withDomain] using dyadicNormalizedDensity_bounds _ θ hθ _ x)
          (dyadicFinPilotMoments θ j x) _
          (by grind) hV y hy m 0 Fin.elim0
        rw [← dyadicIncrementRawMean_eq_with_virtual_parent _ θ hθ j x hx] at hd
        simpa [dyadicPopulationPolynomial] using hd : ∃ B, 0 < B ∧ ∀ Udom, ∀ θ, Admissible (C.withDomain Udom) θ →
        ∀ j, ∀ x ∈ unitCube d, ∀ y, |y| ≤ 1 → ∀ m,
          ‖dyadicPopulationPolynomial C θ j x y m‖ ≤ B)
      refine ⟨2 * B, by positivity, ?_⟩
      intro Udom θ hθ j x hx t m
      have h0 := hb Udom θ hθ j x hx 0 (by norm_num) m
      have h1 := hb Udom θ hθ j x hx 1 (by norm_num) m
      have he0 : dyadicPopulationRawPolynomial C θ j x false m = dyadicPopulationPolynomial C θ j x 0 m := by
        rw [dyadicPopulationPolynomial_affine, zero_smul, sub_zero]
      cases t
      · grind
      · have he : dyadicPopulationRawPolynomial C θ j x true m =
            dyadicPopulationPolynomial C θ j x 0 m - dyadicPopulationPolynomial C θ j x 1 m := by
          rw [dyadicPopulationPolynomial_affine, dyadicPopulationPolynomial_affine]
          simp
        rw [he]
        exact (norm_sub_le _ _).trans (by linarith) : ∃ B, 0 < B ∧ ∀ Udom, ∀ θ, Admissible (C.withDomain Udom) θ →
      ∀ j, ∀ x ∈ unitCube d, ∀ t, ∀ m,
        ‖dyadicPopulationRawPolynomial C θ j x t m‖ ≤ B)
    let R := 2 * anchoredDimension d C.order * Real.sqrt d * B
    refine ⟨R, by positivity, ?_⟩
    intro Udom θ hθ J m x hx y hy hcell t
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ j ∈ Finset.range _, (∑ i, |dyadicPilotRow j x y i|) * B := by
        apply Finset.sum_le_sum
        intro j hj
        exact (finite_row_abs_dot_le_pi_norm _ _).trans
          (mul_le_mul_of_nonneg_left (by grind) (by positivity))
      _ = _ := by
        rw [Finset.sum_mul]
      _ ≤ R := mul_le_mul_of_nonneg_right (dyadicPilotRow_total_abs_le J x y hx hy hcell) hB.le : ∃ R, 0 ≤ R ∧ ∀ Udom, ∀ θ, Admissible (C.withDomain Udom) θ →
    ∀ J, ∀ m, ∀ x ∈ unitCube d, ∀ y ∈ unitCube d,
    y ∈ dyadicPilotCell J x → ∀ t, |dyadicPopulationPilotSum C θ J m t (x, y)| ≤ R)
  refine ⟨Real.sqrt 3 * (1 + R), by positivity, ?_⟩
  intro Udom θ hθ J m x hx y hy hc
  have hcoord i : |dyadicPopulationCoefficients C θ J m (x, y) i| ≤ 1 + R := by
    fin_cases i
    · simpa [dyadicPopulationCoefficients] using hR
    · change |-1 + dyadicPopulationPilotSum C θ J m true _| ≤ 1 + R
      grind
    · change |-dyadicPopulationPilotSum C θ J m false _| ≤ 1 + R
      grind
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc
    (∑ i : Fin 3, ‖dyadicPopulationCoefficients C θ J m (x, y) i‖ ^ 2) ≤ ∑ _i : Fin 3, (1 + R) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact pow_le_pow_left₀ (norm_nonneg _) (by simp_all) 2
    _ = 3 * (1 + R) ^ 2 := by simp
    _ = (Real.sqrt 3 * (1 + R)) ^ 2 := by grind
end

def paperUpperVarpi (C : ModelConstants d) :=
  (d - 4 * C.smoothness) / (d * (d + 4))

def paperUpperEta (C : ModelConstants d) :=
  2 * (d + 4 * C.smoothness) / (d * (d + 4))

def paperUpperSaddle (C : ModelConstants d) :=
  upperSaddleCoefficient C.smoothness d (paperTau C)

def paperUpperShift (C : ModelConstants d) :=
  1 + 2 * (paperUpperEta C + 2) / paperDegreeSlope C

def paperUpperRiskDepthCoefficient (C : ModelConstants d) :=
  2 * (C.smoothness - 1) / (d + 4)

theorem paperUpperEta_pos (C : ModelConstants d) : 0 < paperUpperEta C := by
  have hd : 0 < d := Nat.cast_pos.mpr C.dimension_pos
  have hs := C.smoothness_pos
  unfold paperUpperEta
  positivity

theorem paperDegreeSlope_pos (C : ModelConstants d) (hs : 1 < C.smoothness) :
    0 < paperDegreeSlope C := div_pos (paperSpatialExponent_pos C hs) (paperTau_pos C)

theorem paperDegreeReserve_pos (C : ModelConstants d) (hs : 1 < C.smoothness) :
    0 < paperDegreeReserve C := div_pos (by positivity) (paperSpatialExponent_pos C hs)

theorem paperUpperSaddle_pos (C : ModelConstants d) (hreg : highSmoothnessRegime C) :
    0 < paperUpperSaddle C := by
  have hs := sub_pos.mpr hreg.1
  have hgap := sub_pos.mpr hreg.2
  have htau := paperTau_pos C
  unfold paperUpperSaddle upperSaddleCoefficient
  positivity

theorem paperUpperRiskDepthCoefficient_pos (C : ModelConstants d)
    (hs : 1 < C.smoothness) : 0 < paperUpperRiskDepthCoefficient C := by
  simpa [paperUpperRiskDepthCoefficient] using div_pos (mul_pos (by norm_num) (sub_pos.mpr hs)) (by positivity)

/-- The exact quadratic reserve coefficient, with the original model's tau. -/
theorem paper_upper_saddle_budget_identity (C : ModelConstants d)
    (hreg : highSmoothnessRegime C) :
    paperDegreeSlope C * paperUpperSaddle C ^ 2 / 4 = 2 * paperUpperVarpi C := by
  have hsp : 0 < C.smoothness - 1 := sub_pos.mpr hreg.1
  have htau := paperTau_pos C
  have hgap : 0 < d - 4 * C.smoothness := sub_pos.mpr hreg.2
  unfold paperDegreeSlope paperSpatialExponent paperUpperSaddle upperSaddleCoefficient paperUpperVarpi
  rw [Real.sq_sqrt (by positivity)]
  grind

/-- The exact logarithmic gap, rather than an unspecified logarithmic factor. -/
theorem paper_upper_log_power_identity (C : ModelConstants d)
    (hs : 1 < C.smoothness) :
    paperUpperRiskDepthCoefficient C * (1 + paperDegreeReserve C) / 2 =
      lowerLogPower C.smoothness d + paperLogGap C := by
  have hcard : anchoredDimension d C.order = (paperPolynomialDimension C : ℝ) - 1 := by
    unfold anchoredDimension paperPolynomialDimension
    rw [anchoredIndex_card, Nat.cast_sub (Nat.succ_le_of_lt (Nat.choose_pos (by omega))), Nat.cast_one]
  unfold paperUpperRiskDepthCoefficient paperDegreeReserve paperSpatialExponent lowerLogPower paperLogGap
  grind

/-- Logarithm of the original spatial variance reserve. -/
theorem paper_spatial_reserve_identity (C : ModelConstants d)
    (hreg : highSmoothnessRegime C) (L T) :
    2 * spatialBalanceLog C.smoothness d L T + 2 / d * (L + T) =
      -2 * paperUpperVarpi C * L + paperUpperEta C * T := by
  have hd : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr C.dimension_pos).ne'
  unfold spatialBalanceLog paperUpperVarpi paperUpperEta
  grind

def dyadicLevelFromLogSide (ell) := Nat.ceil (-ell / Real.log 2)

def dyadicRoundedLogSide (ell) := -Real.log 2 * dyadicLevelFromLogSide ell

def dyadicRoundedSide (ell) := Real.exp (dyadicRoundedLogSide ell)

theorem dyadicRoundedLogSide_bounds (hell : ell ≤ 0) :
    ell - Real.log 2 < dyadicRoundedLogSide ell ∧ dyadicRoundedLogSide ell ≤ ell := by
  have hl : 0 < Real.log 2 := by positivity
  have hlo := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg (neg_nonneg.mpr hell) hl.le)) hl
  have hhi := mul_le_mul_of_nonneg_right (Nat.le_ceil (-ell / Real.log 2)) hl.le
  rw [div_mul_cancel₀ _ hl.ne'] at hhi
  rw [add_mul, div_mul_cancel₀ _ hl.ne', one_mul] at hlo
  grind [dyadicRoundedLogSide, dyadicLevelFromLogSide]

theorem dyadicRoundedSide_eq_inv_pow (ell) :
    dyadicRoundedSide ell = (2 ^ dyadicLevelFromLogSide ell)⁻¹ := by
  unfold dyadicRoundedSide dyadicRoundedLogSide
  rw [neg_mul, Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]

theorem dyadicRoundedSide_bounds (hell : ell ≤ 0) :
    Real.exp ell / 2 < dyadicRoundedSide ell ∧ dyadicRoundedSide ell ≤ Real.exp ell := by
  have hlo := dyadicRoundedLogSide_bounds hell
  constructor
  · have h := Real.exp_lt_exp.mpr hlo.1
    rwa [Real.exp_sub, Real.exp_log (by norm_num)] at h
  · exact Real.exp_le_exp.mpr hlo.2

theorem dyadicRounded_noise_bound (hell : ell ≤ 0) (hd : 0 ≤ d) (L) :
    Real.exp (-L - d / 2 * dyadicRoundedLogSide ell) ≤
      Real.exp (d / 2 * Real.log 2) * Real.exp (-L - d / 2 * ell) := by
  have hm := mul_le_mul_of_nonneg_left (dyadicRoundedLogSide_bounds hell).1.le (by positivity : 0 ≤ d / 2)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

def paperAllocatedDepth (C : ModelConstants d) (H x) :=
  roundedTerminalDepth (paperDyadicStep C) (Real.log x)
    (candidateTerminalDepth (paperUpperSaddle C) (paperUpperShift C) H (paperDegreeReserve C) x)

def paperAllocatedLogSide (C : ModelConstants d) (H x) :=
  spatialBalanceLog C.smoothness d (Real.log x) (paperAllocatedDepth C H x)

def paperAllocatedFinestLevel (C : ModelConstants d) (H x) :=
  dyadicLevelFromLogSide (paperAllocatedLogSide C H x)

def paperAllocatedSide (C : ModelConstants d) (H x) :=
  dyadicRoundedSide (paperAllocatedLogSide C H x)

def paperAllocatedRiskScale (C : ModelConstants d) (H x) :=
  Real.exp (-rateExponent C.smoothness d * Real.log x -
    paperUpperRiskDepthCoefficient C * paperAllocatedDepth C H x)

theorem paperAllocatedDepth_eq_level (C : ModelConstants d) (H x) :
    paperAllocatedDepth C H x = paperDyadicStep C *
      paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H x - Real.log x := rfl

theorem eventually_paper_allocated_depth_le_width (C : ModelConstants d)
    (hreg : highSmoothnessRegime C) (hH : 0 < H) :
    ∀ᶠ x : ℝ in atTop, paperAllocatedDepth C H x ≤
      allocationWidth (paperUpperSaddle C) (paperUpperShift C) x := by
  have hw := allocationWidth_tendsto_atTop (paperUpperSaddle_pos C hreg) (paperUpperShift C)
  filter_upwards [hw.eventually (eventually_ge_atTop 2),
    (hw.const_mul_atTop hH).eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_terminal_cell_log_nonneg (paperUpperSaddle_pos C hreg) hH
      _ _] with x hS hHS hLT
  have ht := (roundedTerminalDepth_bounds (paperDyadicStep_pos C) hLT).2
  have hlog : 0 ≤ Real.log (allocationWidth _ _ x) :=
    Real.log_nonneg (by linarith)
  have hlogH :=
    Real.log_nonneg hHS
  have hm := mul_nonneg (paperDegreeReserve_pos C hreg.1).le hlog
  unfold candidateTerminalDepth at ht
  exact ht.trans (by linarith)

/-- The actual finest pair grid refines the allocated terminal pilot grid. -/
theorem eventually_paper_allocated_grid_guard (C : ModelConstants d)
    (hreg : highSmoothnessRegime C) (hH : 0 < H) :
    ∀ᶠ x : ℝ in atTop,
      paperAllocatedLogSide C H x ≤ 0 ∧
      paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H x ≤
        paperAllocatedFinestLevel C H x := by
  filter_upwards [(allocationWidth_tendsto_atTop (paperUpperSaddle_pos C hreg) (paperUpperShift C)).eventually (eventually_ge_atTop 2),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (0 : ℝ)),
    eventually_paper_allocated_depth_le_width C hreg hH] with x hS hL hT
  have hb := quadratic_allocation_budget (paperDegreeSlope_pos C hreg.1)
    (by linarith [paperUpperEta_pos C])
    (by positivity)
    (show allocationWidth _ _ x =
      paperUpperSaddle C * Real.sqrt _ -
        (1 + 2 * (paperUpperEta C + 2) / paperDegreeSlope C) by rfl)
  have hbase : paperDegreeSlope C * (paperUpperSaddle C * Real.sqrt (Real.log x)) ^ 2 / 4 =
      2 * paperUpperVarpi C * Real.log x := by
    rw [mul_pow, Real.sq_sqrt hL]
    calc
      _ = paperDegreeSlope C * paperUpperSaddle C ^ 2 / 4 * Real.log x := by ring
      _ = _ := by rw [paper_upper_saddle_budget_identity C hreg]
  have hm := mul_le_mul_of_nonneg_left hT (paperUpperEta_pos C).le
  have hquad : 0 ≤ paperDegreeSlope C *
      allocationWidth (paperUpperSaddle C) (paperUpperShift C) x ^ 2 / 4 := div_nonneg (mul_nonneg (paperDegreeSlope_pos C hreg.1).le (sq_nonneg _)) (by norm_num)
  have hn : -2 * paperUpperVarpi C * Real.log x +
      paperUpperEta C * paperAllocatedDepth C H x ≤ 0 := by
    linarith
  rw [← paper_spatial_reserve_identity C hreg] at hn
  have hd : 0 < d := Nat.cast_pos.mpr C.dimension_pos
  have hlevel : Real.log x + paperAllocatedDepth C H x =
      paperDyadicStep C * paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H x := by
    rw [paperAllocatedDepth_eq_level]
    ring
  rw [hlevel] at hn
  have hlog : 2 / d * (paperDyadicStep C *
      paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H x) =
      2 * Real.log 2 * paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H x := by
    unfold paperDyadicStep
    field_simp
  have hg : paperAllocatedLogSide C H x + Real.log 2 *
      paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H x ≤ 0 := by
    change spatialBalanceLog C.smoothness d _ _ + _ ≤ 0
    linarith
  have hnonneg : 0 ≤ Real.log 2 *
      paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H x :=
    by positivity
  exact ⟨by linarith, (by
    have hj : (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H x) ≤ -(paperAllocatedLogSide C H x) / Real.log 2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
    exact_mod_cast hj.trans (Nat.le_ceil _))⟩

theorem paper_allocated_pair_noise_bound (C : ModelConstants d)
    (hreg : highSmoothnessRegime C) (H x) (hg : paperAllocatedLogSide C H x ≤ 0) :
    Real.exp (-Real.log x - d / 2 * dyadicRoundedLogSide (paperAllocatedLogSide C H x)) ≤
      Real.exp (d / 2 * Real.log 2) * paperAllocatedRiskScale C H x := by
  have h := dyadicRounded_noise_bound hg (Nat.cast_nonneg d) (Real.log x)
  rwa [paperAllocatedLogSide, spatial_balance_rate hreg.1 hreg.2] at h

/-- The displayed stretched exponential and logarithmic gap are exact. -/
theorem paper_allocated_risk_scale_bracket (C : ModelConstants d)
    (hreg : highSmoothnessRegime C) (hH : 0 < H) :
    ∃ A B, 0 < A ∧ 0 < B ∧ ∀ᶠ x : ℝ in atTop,
      A * Real.exp (-rateExponent C.smoothness d * Real.log x -
        stretchConstant C.smoothness d (paperTau C) * Real.sqrt (Real.log x) +
        (lowerLogPower C.smoothness d + paperLogGap C) * Real.log (Real.log x)) ≤
          paperAllocatedRiskScale C H x ∧
      paperAllocatedRiskScale C H x ≤ B * Real.exp (-rateExponent C.smoothness d * Real.log x -
        stretchConstant C.smoothness d (paperTau C) * Real.sqrt (Real.log x) +
        (lowerLogPower C.smoothness d + paperLogGap C) * Real.log (Real.log x)) := by
  obtain ⟨A, B, hA, hB, hb⟩ := rounded_upper_saddle_scale_bracket
    (paperUpperSaddle_pos C hreg) hH (paperDyadicStep_pos C)
    _ (paperDegreeReserve C) _
    (paperUpperRiskDepthCoefficient_pos C hreg.1).le
  use A, B, hA, hB
  have paper_upper_stretch_identity : paperUpperRiskDepthCoefficient C * paperUpperSaddle C =
    stretchConstant C.smoothness d (paperTau C) := upper_saddle_stretchConstant hreg.1 hreg.2 (paperTau_pos C)
  simpa [paperAllocatedRiskScale, paperAllocatedDepth, paper_upper_stretch_identity, paper_upper_log_power_identity C hreg.1] using hb

theorem uniform_domain_admissible_dyadicPopulationCoefficients_supported_bound (C)
    (hs : 1 < C.smoothness) :
    ∃ Cp, 0 < Cp ∧ ∀ Udom, ∀ θ : RegressionParameter d, Admissible (C.withDomain Udom) θ →
      ∀ J Jh, J ≤ Jh → ∀ m,
      ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
        sameLabelKernel (regularGridCell (2 ^ Jh) (by positivity)) w ≠ 0 →
          ‖dyadicPopulationCoefficients C θ J m w‖ ≤ Cp := by
  obtain ⟨Cp, hCp, hb⟩ := uniform_domain_admissible_dyadicPopulationCoefficients_uniform_bound C hs
  use Cp, hCp
  intro Udom θ hθ J Jh hJJh m
  let := designLaw_isProbability _ θ hθ
  filter_upwards [Measure.quasiMeasurePreserving_fst (ν := designLaw θ).ae
      (designLaw_cube_ae θ),
    Measure.quasiMeasurePreserving_snd (ν := designLaw θ).ae
      (designLaw_cube_ae θ)] with w hx hy hw
  exact hb Udom θ hθ J m w.1 hx w.2 hy (dyadicPilotCell_subset_coarser J Jh hJJh w.1 (by
    change regularGridCell _ (by positivity) w.2 =
      regularGridCell _ (by positivity) w.1
    grind [sameLabelKernel]))

/-- A single bias constant works for every extension domain and original
admissible parameter, at the actual allocation and every dyadic refinement. -/
theorem uniform_domain_eventually_allocated_population_pair_residual (C)
    (hs : 1 < C.smoothness) (a offset H) (ha : 0 < a) (hH : 0 < H) :
    ∃ B, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ Udom, ∀ θ : RegressionParameter d, Admissible (C.withDomain Udom) θ →
      ∀ Jh, paperDyadicTerminalLevel C a offset H n ≤ Jh →
      ∀ᵐ w ∂regularPairDesignMeasure θ (2 ^ Jh) (by positivity),
        |⟪dyadicPopulationCoefficients C θ (paperDyadicTerminalLevel C a offset H n)
            (paperDyadicApproximationDegree C a offset H n) w,
          pairResponseVector (θ.regression w.1) (θ.regression w.2)⟫| ≤
          B * Real.sqrt d * (2 ^ Jh)⁻¹ *
            dyadicPilotScale d (paperDyadicTerminalLevel C a offset H n) ^ (-paperSpatialExponent C) := by
  obtain ⟨E, hE, he⟩ := uniform_domain_admissible_dyadicPopulationResidual_bound C hs
  obtain ⟨B, hB, hb⟩ := eventually_paper_dyadic_bias_budget C hs a offset H ha hH
  use E * B, mul_pos hE hB
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hb] with n hn
  intro Udom θ hθ Jh hJJh
  filter_upwards [regularPairDesignMeasure_cube_ae _ θ hθ _ _,
    regularPairDesignMeasure_dyadic_cell_ae θ Jh] with w hw hc
  have dyadicPopulationCoefficients_residual (J m) : ⟪dyadicPopulationCoefficients C θ J m (w.1, w.2), pairResponseVector (θ.regression w.1) (θ.regression w.2)⟫ =
    dyadicPopulationResidual C θ J m w.1 w.2 := by
    have hsum : ∑ j ∈ Finset.range (J + 1),
        dyadicPilotRow j w.1 w.2 ⬝ᵥ dyadicPopulationPolynomial C θ j w.1 (θ.regression w.1) (m j) =
        dyadicPopulationPilotSum C θ J m false (w.1, w.2) -
          θ.regression w.1 * dyadicPopulationPilotSum C θ J m true (w.1, w.2) := by
      simp only [dyadicPopulationPolynomial_affine, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        Finset.sum_sub_distrib, dyadicPopulationPilotSum]
      rw [Finset.mul_sum]
    rw [pairResponseVector_inner]
    change 1 * θ.regression w.2 + (-1 + dyadicPopulationPilotSum C θ J m true _) * θ.regression w.1 +
      -dyadicPopulationPilotSum C θ J m false _ = dyadicPopulationResidual C θ J m w.1 w.2
    unfold dyadicPopulationResidual
    linarith
  rw [dyadicPopulationCoefficients_residual]
  have hr := by
    simpa using euclideanNorm_le_coordinate_radius (w.2 - w.1)
      _ (by positivity) (regular_grid_same_cell_radius _ _ w.2 w.1 hw.2 hw.1 hc)
  apply (he Udom θ hθ _ _ w.1 hw.1 w.2 hw.2
    (dyadicPilotCell_subset_coarser _ Jh hJJh w.1 hc)).trans
  have hdist : 0 ≤ euclideanNorm (w.2 - w.1) := by unfold euclideanNorm; positivity
  calc
    _ ≤
      _ :=
      by gcongr
    _ ≤ E * (Real.sqrt _ * (2 ^ Jh)⁻¹) *
        (B * dyadicPilotScale d _ ^ (-paperSpatialExponent C)) :=
      mul_le_mul_of_nonneg_right (by gcongr)
        (mul_nonneg hB.le (Real.rpow_nonneg (dyadicPilotScale_pos _ _).le _))
    _ = _ := by ring

/-- The population witnesses consumed by the concrete sharp upper estimator,
with all constants and the eventual sample cutoff uniform over extension domains. -/
theorem uniform_domain_allocated_population_pair_witnesses (C)
    (hreg : highSmoothnessRegime C) {H } (hH : 0 < H) :
    ∃ Cp B, 0 < Cp ∧ 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ Udom, ∀ θ : RegressionParameter d, Admissible (C.withDomain Udom) θ →
      let J := paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H n
      let m := paperDyadicApproximationDegree C (paperUpperSaddle C) (paperUpperShift C) H n
      let Jh := paperAllocatedFinestLevel C H n
      Measurable (dyadicPopulationCoefficients C θ J m) ∧
      (∀ w, dyadicPopulationCoefficients C θ J m w 0 = 1) ∧
      (∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
        sameLabelKernel (regularGridCell (2 ^ Jh) (by positivity)) w ≠ 0 →
          ‖dyadicPopulationCoefficients C θ J m w‖ ≤ Cp) ∧
      ∀ᵐ w ∂regularPairDesignMeasure θ (2 ^ Jh) (by positivity),
        |⟪dyadicPopulationCoefficients C θ J m w,
          pairResponseVector (θ.regression w.1) (θ.regression w.2)⟫| ≤
          B * Real.sqrt d * paperAllocatedSide C H n *
            dyadicPilotScale d J ^ (-paperSpatialExponent C) := by
  obtain ⟨Cp, hCp, hc⟩ := uniform_domain_admissible_dyadicPopulationCoefficients_supported_bound C hreg.1
  obtain ⟨B, hB, hb⟩ := uniform_domain_eventually_allocated_population_pair_residual C hreg.1
    _ _ H (paperUpperSaddle_pos C hreg) hH
  have hg :=
    tendsto_natCast_atTop_atTop.eventually ((eventually_paper_allocated_grid_guard C hreg hH).mono fun _ h => h.2)
  use Cp, B, hCp, hB
  filter_upwards [hb, hg] with n hb hg
  intro Udom θ hθ
  refine ⟨?_, dyadicPopulationCoefficients_first C θ _ _, by tauto, ?_⟩
  · exact dyadicPopulationCoefficients_measurable _ θ hθ _ _
  · simpa [paperAllocatedSide, dyadicRoundedSide_eq_inv_pow, paperAllocatedFinestLevel] using
      hb Udom θ hθ _ hg

section
open Matrix
open scoped Matrix.Norms.L2Operator
theorem pilotModelConstants_withDomain (C) (U : ExtensionDomain d) :
    pilotModelConstants (C.withDomain U) = (pilotModelConstants C).withDomain U := rfl

end

theorem uniform_domain_common_dyadicMultilevel_bounds (C)
    [Nonempty (AnchoredIndex d C.order)] :
    ∃ D A, 0 < D ∧ 0 < A ∧ ∀ U, ∀ θ, Admissible (C.withDomain U) θ →
      ∀ n J L, J ≤ L → ∀ y, |y| ≤ max C.holderBound 1 → ∀ m,
      (∀ j : Fin (J + 1), m j.val + anchoredDimension d C.order + 1 ≤ n) →
      ∀ Λ, 0 < Λ →
      (∀ j : Fin (J + 1), Λ ≤ (n : ℝ) - (m j.val + anchoredDimension d C.order + 1) + 1) →
      (∀ x ∈ unitCube d, ∀ z ∈ unitCube d,
        regularGridCell _ (by positivity) x =
          regularGridCell (2 ^ L) (by positivity) z →
        ∫ t, dyadicMultilevelErrorField C θ n J y m t (x, z) ^ 2 ∂sampleLaw θ n ≤
          4 * (anchoredDimension d C.order * D) ^ 2 * d *
            dyadicMultilevelBudget (dyadicSeriesEnvelope (pilotModelConstants C) A Λ J m) J L) ∧
      ∀ ν,
        MemLp ν 2 (regularPairDesignMeasure θ (2 ^ L) (by positivity)) →
        ∫ t, (∫ w, ν w * dyadicMultilevelErrorField C θ n J y m t w
          ∂regularPairDesignMeasure θ (2 ^ L) (by positivity)) ^ 2 ∂sampleLaw θ n ≤
          4 * C.densityUpper ^ 2 * 2 ^ d *
            (anchoredDimension d C.order * D) ^ 2 * d *
              dyadicMultilevelBudget (dyadicSeriesEnvelope (pilotModelConstants C) A Λ J m) J L / Λ *
            ∫ w, ν w ^ 2 ∂regularPairDesignMeasure θ (2 ^ L) (by positivity) := by
  letI : Nonempty (AnchoredIndex d (pilotModelConstants C).order) :=
    inferInstanceAs (Nonempty (AnchoredIndex d C.order))
  obtain ⟨D, A, hD, hA, hder⟩ := uniform_domain_admissible_dyadic_increment_all_derivative_bound
    (pilotModelConstants C) _ (pilotModelConstants C).holderBound_pos.le
  refine ⟨D, A, hD, hA, ?_⟩
  intro U θ hθ n J L hJL y hy m hdegree Λ hΛ hΛn
  let CE := (pilotModelConstants C).withDomain U
  letI : Nonempty (AnchoredIndex d CE.order) := inferInstanceAs (Nonempty (AnchoredIndex d C.order))
  have hθe := admissible_pilotModelConstants _ θ hθ
  have hd := hder U θ hθe
  have hr := dyadicIncrementKernel_raw_budget_of_derivative CE θ hθe D A hD hA hd
  constructor
  · intro x hx z hz hc
    have dyadicMultilevelErrorField_point_second_of_variance : ∀ n J L, J ≤ L → ∀ x ∈ unitCube d, ∀ z ∈ unitCube d,
      regularGridCell _ (by positivity) x =
        regularGridCell (2 ^ L) (by positivity) z →
      ∀ y, |y| ≤ CE.holderBound → ∀ m,
      (∀ j : Fin (J + 1), m j.val + anchoredDimension d CE.order + 1 ≤ n) →
      ∀ Λ, 0 < Λ →
      (∀ j : Fin (J + 1), Λ ≤ (n : ℝ) - (m j.val + anchoredDimension d CE.order + 1) + 1) →
      ∫ t, dyadicMultilevelErrorField CE θ n J y m t (x, z) ^ 2 ∂sampleLaw θ n ≤
        4 * (anchoredDimension d CE.order * D) ^ 2 * d *
          dyadicMultilevelBudget (dyadicSeriesEnvelope CE A Λ J m) J L := by
      have hpoint : ∀ n j L, j ≤ L → ∀ x ∈ unitCube d, ∀ z ∈ unitCube d,
        regularGridCell _ (by positivity) x =
          regularGridCell (2 ^ L) (by positivity) z →
        ∀ y, |y| ≤ CE.holderBound → ∀ m,
        m + anchoredDimension d CE.order + 1 ≤ n → ∀ Λ, 0 < Λ →
        Λ ≤ (n : ℝ) - (m + anchoredDimension d CE.order + 1) + 1 →
        ∫ t, dyadicPilotErrorField CE θ n j y m t (x, z) ^ 2 ∂sampleLaw θ n ≤
          (dyadicPilotRowCap d CE.order j L * D) ^ 2 * dyadicPilotSeries CE A Λ j m := by
        intro n j L hj x hx z hz hc y hy m hdegree Λ hΛ hΛn
        obtain ⟨hL2, hmean⟩ := dyadicPolynomialPilot_moment_facts CE θ hθe n j x hx y m
          _ hdegree
        have h := (dyadicPolynomialPilot_variance_of_derivative CE θ hθe D A hD hA hd) n j x hx y hy m (dyadicPilotRow j x z) hdegree Λ hΛ hΛn
        rw [variance_eq_integral hL2.aemeasurable, hmean] at h
        apply h.trans
        apply mul_le_mul_of_nonneg_right _ (dyadicPilotSeries_nonneg CE A Λ hΛ.le _ _)
        apply pow_le_pow_left₀ (mul_nonneg (Finset.sum_nonneg (by simp)) hD.le)
        exact mul_le_mul_of_nonneg_right (dyadicPilotRow_sum_abs_le_fine_cell (ℓ := CE.order) j L hj x z hx hz hc.symm) hD.le
      intro n J L hJL x hx z hz hc y hy m hdegree Λ hΛ hΛn
      have hH := dyadicSeriesEnvelope_nonneg CE A Λ hΛ.le J m
      let B := (anchoredDimension d CE.order * D) ^ 2 * d *
        (2 ^ L)⁻¹ ^ 2 * dyadicSeriesEnvelope CE A Λ J m
      have hB : 0 ≤ B := by positivity
      let X (j : Fin (J + 1)) t :=
        dyadicPilotErrorField CE θ n j.val y (m j.val) t (x, z)
      have hX j :=
        (dyadicPilotErrorField_point_moment_facts CE θ hθe n j.val x hx z y _ (hdegree j)).1
      have hE j : ∫ t, X j t ^ 2 ∂sampleLaw θ n ≤ B * (2 ^ j.val) ^ 2 := by
        apply (hpoint n j.val L (by omega)
          x hx z hz hc y hy _ (hdegree j) Λ hΛ (hΛn j)).trans
        rw [dyadicPilotRowCap_square]
        calc
          _ ≤ _ :=
            mul_le_mul_of_nonneg_left ((by
              apply le_trans _ (dyadicSeriesEnvelope_level_le CE A Λ J m j)
              exact le_mul_of_one_le_right (dyadicPilotSeries_nonneg CE A Λ hΛ.le j.val (m j.val)) (by simp))) (by positivity)
          _ = _ := by ring
      apply (secondMoment_dyadic_sum_le _ J X hX B hB hE).trans_eq
      dsimp [dyadicMultilevelBudget]
      ring
    exact dyadicMultilevelErrorField_point_second_of_variance
      n J L hJL x hx z hz hc y hy m hdegree Λ hΛ hΛn
  · intro ν hν
    have dyadicMultilevelErrorField_test_second_of_variance : ∀ n J L, J ≤ L → ∀ y, |y| ≤ CE.holderBound → ∀ m,
      (∀ j : Fin (J + 1), m j.val + anchoredDimension d CE.order + 1 ≤ n) →
      ∀ Λ, 0 < Λ →
      (∀ j : Fin (J + 1), Λ ≤ (n : ℝ) - (m j.val + anchoredDimension d CE.order + 1) + 1) →
      ∀ ν : Covariate d × Covariate d → ℝ,
      MemLp ν 2 (regularPairDesignMeasure θ (2 ^ L) (by positivity)) →
      ∫ t, (∫ w, ν w * dyadicMultilevelErrorField CE θ n J y m t w
        ∂regularPairDesignMeasure θ (2 ^ L) (by positivity)) ^ 2 ∂sampleLaw θ n ≤
        4 * CE.densityUpper ^ 2 * 2 ^ d *
          (anchoredDimension d CE.order * D) ^ 2 * d *
            dyadicMultilevelBudget (dyadicSeriesEnvelope CE A Λ J m) J L / Λ *
          ∫ w, ν w ^ 2 ∂regularPairDesignMeasure θ (2 ^ L) (by positivity) := by
      intro n J L hJL y hy m hdegree Λ hΛ hΛn ν hν
      let M := regularPairDesignMeasure θ (2 ^ L) (by positivity)
      let H := dyadicSeriesEnvelope CE A Λ J m
      have hH : 0 ≤ H := dyadicSeriesEnvelope_nonneg CE A Λ hΛ.le J m
      let I := ∫ w, ν w ^ 2 ∂M
      let B := CE.densityUpper ^ 2 * 2 ^ d *
        (anchoredDimension d CE.order * D) ^ 2 * d *
          (2 ^ L)⁻¹ ^ 2 * (H / Λ) * I
      let X (j : Fin (J + 1)) t :=
        ∫ w, ν w * dyadicPilotErrorField CE θ n j.val y (m j.val) t w ∂M
      have hf j := dyadicPilotErrorField_test_moment_facts CE θ hθe n j.val L
        (by omega) y hy _ (hdegree j) ν hν
      have hE j : ∫ t, X j t ^ 2 ∂sampleLaw θ n ≤ B * (2 ^ j.val) ^ 2 := by
        have h := (dyadicPilotErrorField_test_variance_of_raw_budget CE θ hθe D A hD hA hr) n j.val L (by omega) y hy
          _ (hdegree j) Λ hΛ (hΛn j) ν hν
        rw [variance_of_integral_eq_zero (hf j).1.aemeasurable (hf j).2] at h
        apply h.trans
        change CE.densityUpper ^ 2 / dyadicPilotScale d _ *
          ((dyadicPilotRowCap d CE.order j.val L * D) ^ 2 * dyadicPilotSeries CE A Λ j.val _) * I ≤ _
        rw [dyadicPilotRowCap_square]
        calc
          _ = CE.densityUpper ^ 2 * (anchoredDimension d CE.order * D) ^ 2 *
              d * (2 ^ L)⁻¹ ^ 2 * (2 ^ j.val) ^ 2 *
              (dyadicPilotScale d j.val / dyadicPilotScale d _) *
              (dyadicPilotSeries CE A Λ j.val _ / dyadicPilotScale d j.val) * I := by
            field_simp [(dyadicPilotScale_pos d j.val).ne']
            <;> ring
          _ ≤ CE.densityUpper ^ 2 * (anchoredDimension d CE.order * D) ^ 2 *
              d * (2 ^ L)⁻¹ ^ 2 * (2 ^ j.val) ^ 2 *
              2 ^ d * (H / Λ) * I := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left ((div_le_iff₀ (dyadicPilotScale_pos _ _)).mpr dyadicPilotScale_parent_ratio_le) (by positivity)) ((by
              have h := (mul_le_mul_of_nonneg_left (le_max_right 1 _) (dyadicPilotSeries_nonneg CE A Λ hΛ.le j.val (m j.val))).trans
                (dyadicSeriesEnvelope_level_le CE A Λ J m j)
              apply (le_div_iff₀ hΛ).mpr
              grind)) (div_nonneg (dyadicPilotSeries_nonneg CE A Λ hΛ.le j.val (m j.val))
          (dyadicPilotScale_pos d j.val).le) (by positivity)
          _ = _ := by ring
      have h := secondMoment_dyadic_sum_le _ J X (fun j => (hf j).1) B (by positivity) hE
      have heq : (fun t => ∑ j, X j t) =
          fun t => ∫ w, ν w * dyadicMultilevelErrorField CE θ n J y m t w ∂M := by
        funext t
        exact (dyadicMultilevelErrorField_test_integral_sum CE θ hθe n J L hJL y hy m hdegree ν hν t).symm
      have heqpoint t := congrFun heq t
      simp_rw [heqpoint] at h
      apply h.trans_eq
      dsimp [dyadicMultilevelBudget]
      ring
    exact dyadicMultilevelErrorField_test_second_of_variance
      n J L hJL y hy m hdegree Λ hΛ hΛn ν hν

end NearlyMinimax
