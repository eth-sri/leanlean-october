module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part02
public import NearlyMinimax.Part05
public import NearlyMinimax.Part06
public import NearlyMinimax.Part07
public import NearlyMinimax.Part25
public import NearlyMinimax.Part27
public import NearlyMinimax.Part30
public import NearlyMinimax.Part31

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax.PairUStatistic
section
attribute [local instance] Classical.propDecidable
section
variable {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
variable {ν : Measure Ω} {μ : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
theorem integral_comp_measurePreserving (f : Ω → E)
    (hf : MeasurePreserving f ν μ) (g : E → ℝ) (hg : Measurable g) :
    (∫ x, g (f x) ∂ν) = ∫ y, g y ∂μ := by
  rw [← hf.map_eq]
  exact (integral_map hf.aemeasurable hg.aestronglyMeasurable).symm

omit [IsProbabilityMeasure μ] in
theorem pair_measurePreserving (X : ι → Ω → E)
    (hind : iIndepFun X ν) (hX : ∀ i, MeasurePreserving (X i) ν μ)
    {i j : ι} (hij : i ≠ j) :
    MeasurePreserving (fun x => (X i x, X j x)) ν (μ.prod μ) := by
  refine ⟨(hX i).measurable.prodMk (hX j).measurable, ?_⟩
  rw [(hind.indepFun hij).map_prod_eq_prod_map_map (hX i).aemeasurable
    (hX j).aemeasurable, (hX i).map_eq, (hX j).map_eq]

theorem kernel_pair_memLp (X : ι → Ω → E)
    (hind : iIndepFun X ν) (hX : ∀ i, MeasurePreserving (X i) ν μ)
    {K : E × E → ℝ} (hK : MemLp K 2 (μ.prod μ))
     (hij : i ≠ j) : MemLp (fun x => K (X i x, X j x)) 2 ν :=
  hK.comp_measurePreserving (pair_measurePreserving X hind hX hij)

theorem kernel_pair_integral (X : ι → Ω → E)
    (hind : iIndepFun X ν) (hX : ∀ i, MeasurePreserving (X i) ν μ)
    {K : E × E → ℝ} (hK : Measurable K) (hij : i ≠ j) :
    ∫ x, K (X i x, X j x) ∂ν = ∫ z, K z ∂μ.prod μ :=
  integral_comp_measurePreserving _ (pair_measurePreserving X hind hX hij) K hK

theorem shared_product_integrable {K : E × E → ℝ} (hK : MemLp K 2 (μ.prod μ)) :
    Integrable (fun z => K z.1 * K (z.1.1, z.2))
      ((μ.prod μ).prod μ) := by
  have hm : MeasurePreserving _
      ((μ.prod μ).prod μ) _ :=
    measurePreserving_fst.prod (MeasurePreserving.id μ)
  exact (hK.comp_measurePreserving measurePreserving_fst).integrable_mul (hK.comp_measurePreserving hm)

def rowIntegral (K : E × E → ℝ) (x) := ∫ y, K (x, y) ∂μ

theorem row_product_integrable (hK : MemLp K 2 (μ.prod μ)) :
    Integrable (fun z => K z * rowIntegral (μ := μ) K z.1) (μ.prod μ) := by
  simpa [integral_const_mul, rowIntegral] using (shared_product_integrable hK).integral_prod_left

theorem kernel_shared_product_integral (X : ι → Ω → E)
    (hind : iIndepFun X ν) (hX : ∀ i, MeasurePreserving (X i) ν μ)
     (hmK : Measurable K) (hK : MemLp K 2 (μ.prod μ))
     (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∫ x, K (X i x, X j x) * K (X i x, X k x) ∂ν =
      ∫ x, rowIntegral (μ := μ) K x ^ 2 ∂μ := (integral_comp_measurePreserving _
    ((by
      refine ⟨((hX i).measurable.prodMk (hX j).measurable).prodMk (hX k).measurable, ?_⟩
      rw [(hind.indepFun_prodMk (fun i => (hX i).measurable) i j k hik hjk).map_prod_eq_prod_map_map
          ((hX i).aemeasurable.prodMk (hX j).aemeasurable) (hX k).aemeasurable,
        (pair_measurePreserving X hind hX hij).map_eq, (hX k).map_eq] : MeasurePreserving (fun x => ((X i x, X j x), X k x)) ν ((μ.prod μ).prod μ))) _ (by fun_prop)).trans
    ((by
      rw [integral_prod _ (shared_product_integrable hK)]
      simp [integral_const_mul]
      change ∫ z : E × E, K z * rowIntegral K z.1 ∂μ.prod μ = _
      rw [integral_prod _ (row_product_integrable hK)]
      simp [integral_mul_const, rowIntegral, pow_two] : ∫ z : (E × E) × E, K z.1 * K (z.1.1, z.2) ∂(μ.prod μ).prod μ =
      ∫ x, rowIntegral (μ := μ) K x ^ 2 ∂μ))

/-- Ordered-pair U-statistic with its actual finite sample normalization. -/
def pairAverage (n) (K : E × E → ℝ) (x : Fin n → E) :=
  ((n : ℝ) * (n - 1 : ℕ))⁻¹ * ∑ i, ∑ j with j ≠ i, K (x i, x j)

theorem kernel_pair_sq_integral (X : ι → Ω → E)
    (hind : iIndepFun X ν) (hX : ∀ i, MeasurePreserving (X i) ν μ)
    {K : E × E → ℝ} (hmK : Measurable K) (hij : i ≠ j) :
    ∫ x, K (X i x, X j x) ^ 2 ∂ν = ∫ z, K z ^ 2 ∂μ.prod μ :=
  kernel_pair_integral X hind hX (hmK.pow_const 2) hij

theorem kernel_pair_covariance_le [DecidableEq ι] (X : ι → Ω → E)
    (hind : iIndepFun X ν) (hX : ∀ i, MeasurePreserving (X i) ν μ)
     (hmK : Measurable K) (hK : MemLp K 2 (μ.prod μ))
    (hsym : ∀ x y, K (x, y) = K (y, x))
     (hij : i ≠ j) (hkl : k ≠ l) :
    covariance (fun x => K (X i x, X j x)) (fun x => K (X k x, X l x)) ν ≤
      (∫ x, rowIntegral (μ := μ) K x ^ 2 ∂μ) *
        ((if k = i then 1 else 0) + (if l = i then 1 else 0) +
          (if k = j then 1 else 0) + if l = j then 1 else 0) +
      (∫ z, K z ^ 2 ∂μ.prod μ) *
        ((if (k, l) = (i, j) then 1 else 0) + if (k, l) = (j, i) then 1 else 0) := by
  have hA : 0 ≤ ∫ z, K z ^ 2 ∂μ.prod μ := by positivity
  have hB : 0 ≤ ∫ x, rowIntegral (μ := μ) K x ^ 2 ∂μ := by positivity
  rw [covariance_eq_sub (kernel_pair_memLp X hind hX hK hij)
    (kernel_pair_memLp X hind hX hK hkl)]
  simp
  rw [kernel_pair_integral X hind hX hmK hij, kernel_pair_integral X hind hX hmK hkl, (by
    classical
    by_cases hik : i = k
    · subst k
      by_cases hjl : j = l
      · subst l
        simpa [pow_two] using
          kernel_pair_sq_integral X hind hX hmK hij
      · have hji := Ne.symm hij
        simp [hjl, hji]
        exact kernel_shared_product_integral X hind hX hmK hK hij hkl hjl
    · by_cases hil : i = l
      · subst l
        by_cases hjk : j = k
        · subst k
          have he : (fun x => K (X i x, X j x) * K (X j x, X i x)) =
              fun x => K (X i x, X j x) ^ 2 := by
            grind
          rw [he]
          simpa using kernel_pair_sq_integral X hind hX hmK hij
        · simp [hik, hjk]
          have he : (fun x => K (X i x, X j x) * K (X k x, X i x)) =
              fun x => K (X i x, X j x) * K (X i x, X k x) := by
            grind
          rw [he]
          exact kernel_shared_product_integral X hind hX hmK hK hij hik hjk
      · by_cases hjk : j = k
        · subst k
          have he : (fun x => K (X i x, X j x) * K (X j x, X l x)) =
              fun x => K (X j x, X i x) * K (X j x, X l x) := by
            grind
          rw [he]
          simp [hik, hil]
          exact kernel_shared_product_integral X hind hX hmK hK (Ne.symm hij) hkl hil
        · by_cases hjl : j = l
          · subst l
            have he : (fun x => K (X i x, X j x) * K (X k x, X j x)) =
                fun x => K (X j x, X i x) * K (X j x, X k x) := by
              grind
            rw [he]
            simp [hik, hjk]
            exact kernel_shared_product_integral X hind hX hmK hK (Ne.symm hij)
              (Ne.symm hkl) hik
          · simp [hik, hil, hjk, hjl]
            have he := ((hind.indepFun_prodMk_prodMk (fun i => (hX i).measurable)
              i j k l hik hil hjk hjl).comp hmK hmK).integral_fun_mul_eq_mul_integral
              (hmK.comp ((hX i).measurable.prodMk (hX j).measurable)).aestronglyMeasurable
              (hmK.comp ((hX k).measurable.prodMk (hX l).measurable)).aestronglyMeasurable
            simp at he
            rw [he, kernel_pair_integral X hind hX hmK hij, kernel_pair_integral X hind hX hmK hkl,
              pow_two] : ∫ x, K (X i x, X j x) * K (X k x, X l x) ∂ν =
    if i = k ∧ j = l ∨ i = l ∧ j = k then ∫ z, K z ^ 2 ∂μ.prod μ
    else if i = k ∨ i = l ∨ j = k ∨ j = l then
      ∫ x, rowIntegral (μ := μ) K x ^ 2 ∂μ else (∫ z, K z ∂μ.prod μ) ^ 2)]
  by_cases hik : i = k <;> by_cases hil : i = l <;>
    by_cases hjk : j = k <;> by_cases hjl : j = l <;>
    subst_vars <;>
    simp_all only [Prod.mk.injEq, eq_comm, and_true, or_true, and_false, or_false, ite_true, ite_false] <;> nlinarith

theorem pairAverage_eq_orderedPairs (K) (x : Fin n → E) :
    pairAverage n K x =
      ((n : ℝ) * (n - 1 : ℕ))⁻¹ * ∑ p ∈ orderedPairs n, K (x p.1, x p.2) := by
  rw [pairAverage, sum_orderedPairs]

theorem pairAverage_memLp_two (X)
    (hind : iIndepFun X ν) (hX : ∀ i, MeasurePreserving (X i) ν μ)
     (hK : MemLp K 2 (μ.prod μ)) :
    MemLp (fun x => pairAverage n K fun i => X i x) 2 ν := by
  simp [pairAverage_eq_orderedPairs]
  apply MemLp.const_mul
  apply memLp_finsetSum
  intro p hp
  exact kernel_pair_memLp X hind hX hK (Finset.mem_filter.mp hp).2

/-- Mean-squared fluctuation form used by the ratio estimators. -/
theorem pairAverage_centered_sq_le (hn : 2 ≤ n) (X)
    (hind : iIndepFun X ν) (hX : ∀ i, MeasurePreserving (X i) ν μ)
     (hmK : Measurable K) (hK : MemLp K 2 (μ.prod μ))
    (hsym : ∀ x y, K (x, y) = K (y, x)) :
    ∫ x, (pairAverage n K (fun i => X i x) - ∫ z, K z ∂μ.prod μ) ^ 2 ∂ν ≤
      4 / n * ∫ x, rowIntegral (μ := μ) K x ^ 2 ∂μ +
      2 / (n * (n - 1 : ℕ)) * ∫ z, K z ^ 2 ∂μ.prod μ := by
  have hv : variance (fun x => pairAverage n K fun i => X i x) ν ≤
    4 / n * ∫ x, rowIntegral (μ := μ) K x ^ 2 ∂μ +
    2 / (n * (n - 1 : ℕ)) * ∫ z, K z ^ 2 ∂μ.prod μ := by
    let A := ∫ z, K z ^ 2 ∂μ.prod μ
    let B := ∫ x, rowIntegral (μ := μ) K x ^ 2 ∂μ
    let Y : Fin n × Fin n → Ω → ℝ := fun p x => K (X p.1 x, X p.2 x)
    have hsum : ∑ p ∈ orderedPairs n, ∑ q ∈ orderedPairs n,
        covariance (Y p) (Y q) ν ≤
        n * (n - 1 : ℕ) * (4 * (n - 1 : ℕ) * B + 2 * A) := by
      calc
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro p hp
          apply Finset.sum_le_sum
          intro q hq
          exact kernel_pair_covariance_le X hind hX hmK hK hsym
              (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
        _ = _ := Finset.sum_congr rfl fun p hp => overlap_majorant_sum hp A B
        _ = _ := by
          simp only [Finset.sum_const, orderedPairs_card, nsmul_eq_mul, Nat.cast_mul]
    simp only [pairAverage_eq_orderedPairs]
    rw [variance_const_mul, variance_fun_sum' (by
      intro p hp
      exact kernel_pair_memLp X hind hX hK (Finset.mem_filter.mp hp).2)]
    calc
      _ ≤ ((n : ℝ) * (n - 1 : ℕ))⁻¹ ^ 2 *
          (n * (n - 1 : ℕ) * (4 * (n - 1 : ℕ) * B + 2 * A)) :=
        by gcongr
      _ = _ := by
        have hm0 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast by grind
        grind
  rwa [variance_eq_integral (pairAverage_memLp_two X hind hX hK).aemeasurable,
    (by
      simp only [pairAverage_eq_orderedPairs]
      rw [integral_const_mul, integral_finsetSum]
      · have he : ∑ p ∈ orderedPairs n, ∫ x, K (X p.1 x, X p.2 x) ∂ν =
            ∑ _p ∈ orderedPairs n, ∫ z, K z ∂μ.prod μ := by
          apply Finset.sum_congr rfl
          intro p hp
          exact kernel_pair_integral X hind hX hmK (Finset.mem_filter.mp hp).2
        rw [he, Finset.sum_const, orderedPairs_card, nsmul_eq_mul, Nat.cast_mul]
        have hN : (n : ℝ) * (n - 1 : ℕ) ≠ 0 := by
          have hmp : 0 < n - 1 := by omega
          positivity
        grind
      · intro p hp
        exact (kernel_pair_memLp X hind hX hK (Finset.mem_filter.mp hp).2).integrable (by norm_num) : ∫ x, pairAverage n K fun i => X i x ∂ν = ∫ z, K z ∂μ.prod μ)] at hv
end

end

end NearlyMinimax.PairUStatistic

namespace NearlyMinimax
section
attribute [local instance] Classical.propDecidable
section Partition
variable {X B : Type*} [MeasurableSpace X] [Fintype B] [MeasurableSpace B]
  [MeasurableSingletonClass B] [MeasurableEq B]
  (μ : Measure X) [IsProbabilityMeasure μ] (label : X → B) (hlabel : Measurable label)
include hlabel

def labelLocalizedKernel (g : X → ℝ) (z : X × X) :=
  if label z.1 = label z.2 then g z.2 else 0

theorem labelLocalizedKernel_integrable (g) (hg : Integrable g μ) :
    Integrable (labelLocalizedKernel label g) (μ.prod μ) := by
  have he : labelLocalizedKernel label g =
      {z : X × X | label z.1 = label z.2}.indicator fun z => g z.2 := by
    rfl
  rw [he]
  exact (hg.comp_snd μ).indicator
    (by measurability)

theorem labelLocalizedKernel_integral_le (g) (hg : Integrable g μ)
    (M) (hloc : ∀ c,
      ∫ x, (label ⁻¹' {c}).indicator g x ∂μ ≤ M * μ.real (label ⁻¹' {c})) :
    ∫ z, labelLocalizedKernel label g z ∂μ.prod μ ≤
      M * ∑ c : B, μ.real (label ⁻¹' {c}) ^ 2 := by
  rw [integral_prod _ (labelLocalizedKernel_integrable μ label hlabel g hg)]
  have labelLocalizedKernel_row (x : X) : (∫ y, labelLocalizedKernel label g (x, y) ∂μ) =
    ∫ y, (label ⁻¹' {label x}).indicator g y ∂μ := by simp [labelLocalizedKernel, Set.indicator_apply, eq_comm]
  simp_rw [labelLocalizedKernel_row]
  have hi := (labelLocalizedKernel_integrable μ label hlabel g hg).integral_prod_left
  simp_rw [labelLocalizedKernel_row] at hi
  calc
    _ ≤ _ := by
      exact integral_mono hi (((by
        have hm : Measurable fun x => μ.real _ :=
          (measurable_of_countable fun c => μ.real (label ⁻¹' {c})).comp hlabel
        apply (MemLp.of_bound hm.aestronglyMeasurable 1 (p := 1) ?_).integrable (by norm_num)
        filter_upwards [] with x
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        simp : Integrable (fun x => μ.real (label ⁻¹' {label x})) μ)).const_mul M) fun x => by grind
    _ = _ := by
      rw [integral_const_mul,
        finite_label_integral μ label hlabel fun c => μ.real (label ⁻¹' {c})]
      ring

end Partition

end

abbrev PairVector := EuclideanSpace ℝ (Fin 3)

def pairResponseVector (y y' : ℝ) : PairVector := WithLp.toLp 2 ![y', y, 1]

def pairCoordinateVector (i : Fin 3) : PairVector :=
  WithLp.toLp 2 (Pi.single i 1)

def pairNoiseOperator : PairVector →L[ℝ] PairVector :=
  InnerProductSpace.rankOne ℝ (pairCoordinateVector 0) (pairCoordinateVector 0) +
    InnerProductSpace.rankOne ℝ (pairCoordinateVector 1) (pairCoordinateVector 1)

def pairScoreOperator (V y y' : ℝ) : PairVector →L[ℝ] PairVector :=
  InnerProductSpace.rankOne ℝ (pairResponseVector y y') (pairResponseVector y y') -
    V • pairNoiseOperator

theorem pairResponseVector_norm_sq (y y') :
    ‖pairResponseVector y y'‖ ^ 2 = y' ^ 2 + y ^ 2 + 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [pairResponseVector, Fin.sum_univ_succ, add_assoc]

theorem pairCoordinateVector_norm (i) : ‖pairCoordinateVector i‖ = 1 := by
  simp [pairCoordinateVector]

theorem pairNoiseOperator_norm_le : ‖pairNoiseOperator‖ ≤ 2 := by
  have h := norm_add_le
    (InnerProductSpace.rankOne ℝ (pairCoordinateVector 0) (pairCoordinateVector 0))
    (InnerProductSpace.rankOne ℝ (pairCoordinateVector 1) (pairCoordinateVector 1))
  norm_num [pairCoordinateVector_norm] at h
  exact h

theorem pairScoreOperator_norm_sq_le (V y y') :
    ‖pairScoreOperator V y y'‖ ^ 2 ≤ 6 * (y ^ 4 + y' ^ 4 + 1) + 8 * V ^ 2 := by
  have hn : ‖pairScoreOperator V y y'‖ ≤ ‖pairResponseVector y y'‖ ^ 2 + 2 * |V| := by
    apply (norm_sub_le _ _).trans
    simp [norm_smul]
    have hp := mul_le_mul_of_nonneg_left pairNoiseOperator_norm_le (abs_nonneg V)
    linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hr : ‖pairResponseVector y y'‖ ^ 4 ≤ 3 * (y ^ 4 + y' ^ 4 + 1) := by
    rw [show ‖pairResponseVector y y'‖ ^ 4 = (‖pairResponseVector y y'‖ ^ 2) ^ 2 by ring,
      pairResponseVector_norm_sq]
    nlinarith [sq_nonneg (y ^ 2 - 1), sq_nonneg (y' ^ 2 - 1)]
  have hv := sq_abs V
  nlinarith [sq_nonneg (‖pairResponseVector y y'‖ ^ 2 - 2 * |V|)]

theorem pairResponseVector_continuous :
    Continuous fun z : ℝ × ℝ => pairResponseVector z.1 z.2 := by
  apply (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).comp
  fun_prop

theorem pairResponseVector_inner (a y y') :
    ⟪a, pairResponseVector y y'⟫ = a 0 * y' + a 1 * y + a 2 := by
  simp [PiLp.inner_apply, pairResponseVector]
  simp [Fin.sum_univ_succ]
  ring

theorem pairNoiseOperator_inner (a b) :
    ⟪a, pairNoiseOperator b⟫ = a 0 * b 0 + a 1 * b 1 := by
  simp only [pairNoiseOperator, ContinuousLinearMap.add_apply, inner_add_right,
    InnerProductSpace.inner_right_rankOne_apply]
  simp [pairCoordinateVector, PiLp.inner_apply]

section
set_option synthInstance.maxHeartbeats 200000
def boundedRegression (C : ModelConstants d) (θ : RegressionParameter d)
    (x) := clip (-C.holderBound) C.holderBound (θ.regression x)

theorem boundedRegression_eq_on_cube (C θ) (hθ : Admissible C θ)
    (hx : x ∈ unitCube d) : boundedRegression C θ x = θ.regression x := by
  have h := abs_le.mp (admissible_regression_value_bound C θ hθ x hx)
  have clip_target : clip (-C.holderBound) C.holderBound (θ.regression x) = (θ.regression x) := by grind [clip]
  exact clip_target

def boundedPairRegressionOperator (C : ModelConstants d) (θ : RegressionParameter d)
    (w : Covariate d × Covariate d) : PairVector →L[ℝ] PairVector :=
  InnerProductSpace.rankOne ℝ
    (pairResponseVector (boundedRegression C θ w.1) (boundedRegression C θ w.2))
    (pairResponseVector (boundedRegression C θ w.1) (boundedRegression C θ w.2))

theorem boundedPairRegressionOperator_norm_le (C θ) (w : Covariate d × Covariate d) :
    ‖boundedPairRegressionOperator C θ w‖ ≤ 2 * C.holderBound ^ 2 + 1 := by
  rw [boundedPairRegressionOperator, InnerProductSpace.norm_rankOne, ← pow_two,
    pairResponseVector_norm_sq]
  have boundedRegression_abs_le (x : Covariate d) : |boundedRegression C θ x| ≤ C.holderBound := abs_le.2 (clip_mem_Icc (x := θ.regression x)
      (show -C.holderBound ≤ C.holderBound by linarith [C.holderBound_pos]))
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (boundedRegression_abs_le w.1) 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (boundedRegression_abs_le w.2) 2
  simp at h1 h2
  linarith

theorem boundedPairRegressionOperator_symmetric (C θ) (w : Covariate d × Covariate d) (a b) :
    ⟪a, boundedPairRegressionOperator C θ w b⟫ = ⟪boundedPairRegressionOperator C θ w a, b⟫ := by
  simp [boundedPairRegressionOperator, inner_smul_right, real_inner_comm]
  ring

theorem boundedPairRegressionOperator_measurable_apply (C θ) (hθ : Admissible C θ) :
    Measurable fun z : (Covariate d × Covariate d) × PairVector =>
      boundedPairRegressionOperator C θ z.1 z.2 := by
  have boundedRegression_measurable : Measurable (boundedRegression C θ) := (clip_lipschitz _ _).continuous.measurable.comp hθ.2.1
  have hv : Measurable fun w : Covariate d × Covariate d =>
      pairResponseVector (boundedRegression C θ w.1) (boundedRegression C θ w.2) :=
    pairResponseVector_continuous.measurable.comp
      (((boundedRegression_measurable).comp measurable_fst).prodMk
        ((boundedRegression_measurable).comp measurable_snd))
  have hi : Measurable fun z : (Covariate d × Covariate d) × PairVector =>
      ⟪pairResponseVector _ _, z.2⟫ :=
    (hv.comp measurable_fst).inner measurable_snd
  exact (continuous_fst.smul continuous_snd).measurable.comp (hi.prodMk (hv.comp measurable_fst))

theorem regularPairDesignMeasure_cube_ae (C θ) (hθ : Admissible C θ)
    (k hk) :
    ∀ᵐ w ∂regularPairDesignMeasure θ k hk, w.1 ∈ unitCube d ∧ w.2 ∈ unitCube d := by
  let := designLaw_isProbability C θ hθ
  apply (Measure.smul_absolutelyContinuous.trans Measure.absolutelyContinuous_restrict).ae_le
  filter_upwards [Measure.quasiMeasurePreserving_fst (ν := designLaw θ).ae
      (designLaw_cube_ae θ),
    Measure.quasiMeasurePreserving_snd (ν := designLaw θ).ae
      (designLaw_cube_ae θ)] with w hx hy
  tauto

theorem boundedPairRegressionOperator_eq_ae (C)
    (θ : RegressionParameter d) (hθ : Admissible C θ) (k hk) :
    boundedPairRegressionOperator C θ =ᵐ[regularPairDesignMeasure θ k hk]
      fun w => InnerProductSpace.rankOne ℝ (pairResponseVector (θ.regression w.1) (θ.regression w.2))
        (pairResponseVector (θ.regression w.1) (θ.regression w.2)) := by
  filter_upwards [regularPairDesignMeasure_cube_ae C θ hθ k hk] with w hw
  grind [boundedPairRegressionOperator, boundedRegression_eq_on_cube]
end

section
open Matrix
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxHeartbeats 200000
theorem dyadicPilotRow_field_measurable (j) :
    Measurable fun w : Covariate d × Covariate d => dyadicPilotRow (ℓ := ℓ) j w.1 w.2 := by
  apply measurable_pi_iff.mpr
  intro i
  exact ((anchoredMonomial_continuous _).comp
    (by fun_prop)).measurable

theorem regularPairDesignMeasure_same_cell_ae (θ : RegressionParameter d)
    (k hk) :
    ∀ᵐ w ∂regularPairDesignMeasure θ k hk, regularGridCell k hk w.1 = regularGridCell k hk w.2 := by
  apply Measure.ae_smul_measure
  exact ae_restrict_mem (measurableSet_eq_fun
    ((regular_grid_cell_measurable k hk).comp measurable_fst)
    ((regular_grid_cell_measurable k hk).comp measurable_snd))

def dyadicPilotRowCap (d ℓ j J) :=
  anchoredDimension d ℓ * 2 ^ j * Real.sqrt d * (2 ^ J)⁻¹

theorem dyadicPilotRowCap_nonneg (d ℓ j J) : 0 ≤ dyadicPilotRowCap d ℓ j J := by
  unfold dyadicPilotRowCap
  positivity

theorem dyadicPilotRow_pair_cap (C)
    (θ : RegressionParameter d) (hθ : Admissible C θ) (j J) (hj : j ≤ J) :
    ∀ᵐ w ∂regularPairDesignMeasure θ (2 ^ J) (by positivity),
      ∑ i, |dyadicPilotRow (ℓ := ℓ) j w.1 w.2 i| ≤ dyadicPilotRowCap d ℓ j J := by
  filter_upwards [regularPairDesignMeasure_cube_ae C θ hθ _ _,
    regularPairDesignMeasure_same_cell_ae θ _ _] with w hw hc
  exact dyadicPilotRow_sum_abs_le_fine_cell j J hj w.1 w.2 hw.1 hw.2 hc.symm

def dyadicPilotErrorField (C θ n j y m z) (w : Covariate d × Covariate d) :=
  dyadicPolynomialPilot C n j w.1 y m (dyadicPilotRow j w.1 w.2) z -
    incrementFinScalar _ C.densityLower C.densityUpper
      (anchoredFinTransport d C.order) y m (dyadicPilotRow j w.1 w.2)
        (dyadicIncrementRawMean θ j w.1)

/-- Every L² test of the actual centered pilot error is truly L² and has
mean zero under the original sample law. -/
theorem dyadicPilotErrorField_test_moment_facts (C)
    [Nonempty (AnchoredIndex d C.order)] (θ) (hθ : Admissible C θ)
    (n j J) (hj : j ≤ J) (y) (hy : |y| ≤ C.holderBound) (m)
    (hdegree : m + anchoredDimension d C.order + 1 ≤ n)
    (ν : Covariate d × Covariate d → ℝ)
    (hν : MemLp ν 2 (regularPairDesignMeasure θ (2 ^ J) (by positivity))) :
    MemLp (fun z => ∫ w, ν w * dyadicPilotErrorField C θ n j y m z w
      ∂regularPairDesignMeasure θ (2 ^ J) (by positivity)) 2 (sampleLaw θ n) ∧
    ∫ z, ∫ w, ν w * dyadicPilotErrorField C θ n j y m z w
      ∂regularPairDesignMeasure θ (2 ^ J) (by positivity) ∂sampleLaw θ n = 0 := by
  let := sampleLaw_isProbability C θ hθ n
  let M := regularPairDesignMeasure θ (2 ^ J) (by positivity)
  let := regularPairDesignMeasure_isFinite C θ hθ (2 ^ J) (by positivity)
  let R := m + anchoredDimension d C.order + 1
  let H (w : Covariate d × Covariate d) (r : Fin R) :=
    dyadicIncrementKernel C θ j w.1 y m (dyadicPilotRow j w.1 w.2) (r.val + 1)
  have hH (r : Fin R) :=
    dyadicIncrementKernel_weighted_integrable C θ hθ j y hy m (r.val + 1) _
      (dyadicPilotRow_field_measurable j) M _
      (dyadicPilotRowCap_nonneg _ _ _ _) ((regularPairDesignMeasure_cube_ae C θ hθ _ _).mono (by grind)) (dyadicPilotRow_pair_cap (ℓ := C.order) C θ hθ j J hj) ν hν
  obtain ⟨hind, hmeas, hid, hL2, hmean⟩ := incrementGlobalVector_sample_facts C θ hθ j
  have integrated_centered_lift_moment_facts (X : Fin n → (Fin n → Observation d) → Fin (Fintype.card (IncrementGlobalIndex d C.order j)) → ℝ) (m) (hind : iIndepFun X (sampleLaw θ n)) (hmeas : ∀ j', Measurable (X j')) (hid : ∀ i j', IdentDistrib (X i) (X j') (sampleLaw θ n) (sampleLaw θ n)) (hL2 : ∀ j' a, MemLp (fun ω => X j' ω a) 2 (sampleLaw θ n)) (hmean : ∀ j' a, ∫ ω, X j' ω a ∂(sampleLaw θ n) = m a) : MemLp (fun ω => ∫ w, ν w * LiftL2.centeredKernelExpansion 0 (H w)
      (fun j ω => X j ω - m) ω ∂M) 2 (sampleLaw θ n) ∧
    ∫ ω, ∫ w, ν w * LiftL2.centeredKernelExpansion 0 (H w)
      (fun j ω => X j ω - m) ω ∂M ∂(sampleLaw θ n) = 0 := by
    have heq : (fun ω => ∫ w,
        ν w * LiftL2.centeredKernelExpansion 0 (H w) (fun j' ω => X j' ω - m) ω ∂M) =
        LiftL2.centeredKernelExpansion 0 (fun r => ∫ w, ν w • H w r ∂M)
          fun j' ω => X j' ω - m := by
      funext ω
      exact NearlyMinimax.FieldLiftCovariance.centered_expansion_integral_commute _ ν H hH ω
    rw [heq]
    obtain ⟨hi, hm, _, hlp, hzero⟩ := LiftL2.centerObservations_l2 X m
      hind hmeas hid hL2 hmean
    exact ⟨LiftL2.centeredKernelExpansion_memLp_two _ _ _ hi hm hlp,
      LiftL2.centeredKernelExpansion_expectation _ _ _ hi hm hlp hzero⟩
  have h := integrated_centered_lift_moment_facts
    (fun i (z : Fin n → Observation d) => incrementGlobalVector j _)
    _ hind hmeas hid hL2 hmean
  have heq : (fun z => ∫ w, ν w *
      LiftL2.centeredKernelExpansion 0 (H w)
        (fun i z => incrementGlobalVector j (z i) - incrementGlobalMean θ j) z ∂M) =
      fun z => ∫ w, ν w * dyadicPilotErrorField C θ n j y m z w ∂M := by
    funext z
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun w => congrArg _
      (dyadicPolynomialPilot_centered_global C θ hθ n j w.1 y m _ hdegree z)
  rwa [heq] at h
end

theorem secondMoment_dyadic_sum_le [MeasurableSpace Ω]
    (μ : Measure Ω) (J) (X : Fin (J + 1) → Ω → ℝ)
    (hX : ∀ j, MemLp (X j) 2 μ) (B) (hB : 0 ≤ B)
    (hE : ∀ j, ∫ z, X j z ^ 2 ∂μ ≤ B * (2 ^ j.val) ^ 2) :
    ∫ z, (∑ j, X j z) ^ 2 ∂μ ≤ 4 * B * (2 ^ J) ^ 2 := by
  have secondMoment_sum_le_weighted (w : (Fin (J + 1)) → ℝ) (hw : ∀ i, 0 < w i) (hE : ∀ i, ∫ z, X i z ^ 2 ∂μ ≤ B * w i ^ 2) : ∫ z, (∑ i, X i z) ^ 2 ∂μ ≤ B * (∑ i, w i) ^ 2 := by
    classical
    have hi (i) : Integrable (fun z => X i z ^ 2 / w i) μ :=
      (hX i).integrable_sq.div_const _
    have hpoint (z) : (∑ i, X i z) ^ 2 ≤ (∑ i, w i) * ∑ i, X i z ^ 2 / w i := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (by grind) fun i _ => div_nonneg (sq_nonneg _) (hw i).le
      intro i _
      exact le_of_eq (by grind)
    have hm := integral_mono (memLp_finsetSum _ (by tauto)).integrable_sq
      (by fun_prop) hpoint
    rw [integral_const_mul, integral_finsetSum Finset.univ (by fun_prop)] at hm
    have hterms : ∑ i, ∫ z, X i z ^ 2 / w i ∂μ ≤ B * ∑ i, w i := by
      rw [Finset.mul_sum]
      gcongr with i
      rw [integral_div]
      apply (div_le_div_of_nonneg_right (hE i) (by grind)).trans_eq
      grind
    exact (hm.trans
        (mul_le_mul_of_nonneg_left hterms (Finset.sum_nonneg (by grind)))).trans_eq (by ring)
  have h := secondMoment_sum_le_weighted _
    (by simp) hE
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ((by
    rw [Fin.sum_univ_eq_sum_range]
    have h := geom_sum_mul_of_one_le (by norm_num : (1 : ℝ) ≤ 2) (J + 1)
    norm_num at h
    rw [h, pow_succ]
    linarith : ∑ j : Fin (J + 1), 2 ^ j.val ≤ 2 * (2 : ℝ) ^ J)) 2) hB]

def dyadicPilotSeries (C : ModelConstants d) (A Λ j m) :=
  ∑ k : Fin (m + anchoredDimension d C.order + 1),
    (k.val + 1).factorial *
      (A ^ 2 * (Fintype.card (incrementVariables (anchoredDimension d C.order)) *
        preconditionedPilotMomentConstant C C.order * dyadicPilotScale d j) / Λ) ^ (k.val + 1)

theorem dyadicPilotSeries_nonneg (C : ModelConstants d) (A Λ)
    (hΛ : 0 ≤ Λ) (j m) : 0 ≤ dyadicPilotSeries C A Λ j m := by
  unfold dyadicPilotSeries
  have hp := preconditionedPilotMomentConstant_pos C C.order
  have hk := dyadicPilotScale_pos d j
  positivity

def dyadicSeriesEnvelope (C : ModelConstants d) (A Λ J) (m : ℕ → ℕ) :=
  Finset.univ.sup' Finset.univ_nonempty fun j : Fin (J + 1) =>
    dyadicPilotSeries C A Λ j.val (m j.val) * max 1 (Λ / dyadicPilotScale d j.val)

theorem dyadicSeriesEnvelope_level_le (C : ModelConstants d) (A Λ J m) (j : Fin (J + 1)) :
    dyadicPilotSeries C A Λ j.val (m j.val) * max 1 (Λ / dyadicPilotScale d j.val) ≤
      dyadicSeriesEnvelope C A Λ J m :=
  Finset.le_sup' (fun j : Fin (J + 1) =>
    dyadicPilotSeries C A Λ j.val (m j.val) * max 1 (Λ / dyadicPilotScale d j.val)) (Finset.mem_univ j)

theorem dyadicSeriesEnvelope_nonneg (C : ModelConstants d) (A Λ)
    (hΛ : 0 ≤ Λ) (J m) : 0 ≤ dyadicSeriesEnvelope C A Λ J m := by
  apply le_trans _ (dyadicSeriesEnvelope_level_le C A Λ J m ⟨0, by omega⟩)
  exact mul_nonneg (dyadicPilotSeries_nonneg C A Λ hΛ _ _) (by simp)

theorem dyadicPilotScale_parent_ratio_le :
    dyadicPilotScale d j ≤ 2 ^ d * dyadicPilotScale d (j - 1) := by
  cases j with
  | zero => simpa [dyadicPilotScale] using one_le_pow₀ (by simp)
  | succ j => simpa [dyadicPilotScale] using le_of_eq (by ring)

theorem centeredKernelExpansion_field_measurable
    [MeasurableSpace Ω] [MeasurableSpace W]
    (H : W → (r : Fin R) → ContinuousMultilinearMap ℝ
      _ ℝ)
    (hH : ∀ r, Measurable fun w => H w r)
    (X : Fin n → Ω → Fin p → ℝ) (hX : ∀ i, Measurable (X i)) :
    Measurable fun t : Ω × W => LiftL2.centeredKernelExpansion 0 (H t.2) X t.1 := by
  classical
  unfold LiftL2.centeredKernelExpansion LiftL2.kernelStatistic LiftL2.kernelSum
  simp only [zero_add]
  apply Finset.measurable_sum
  intro r _
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro e _
  have hmH : Measurable fun t : Ω × W => H t.2 r := by fun_prop
  exact (continuous_eval).measurable.comp (hmH.prodMk (by fun_prop))

def dyadicMultilevelErrorField (C θ n J y) (m : ℕ → ℕ) (z)
    (w : Covariate d × Covariate d) :=
  ∑ j : Fin (J + 1), dyadicPilotErrorField C θ n j.val y (m j.val) z w

def dyadicMultilevelBudget (H : ℝ) (J L) :=
  (2 ^ L)⁻¹ ^ 2 * (2 ^ J) ^ 2 * H

theorem dyadicPilotRowCap_square (d ℓ j L D) :
    (dyadicPilotRowCap d ℓ j L * D) ^ 2 =
      (anchoredDimension d ℓ * D) ^ 2 * d *
        (2 ^ L)⁻¹ ^ 2 * (2 ^ j) ^ 2 := by
  grind [dyadicPilotRowCap]

theorem dyadicPilotErrorField_point_moment_facts (C)
    [Nonempty (AnchoredIndex d C.order)] (θ) (hθ : Admissible C θ)
    (n j x) (hx : x ∈ unitCube d) (z y m) (hdegree : m + anchoredDimension d C.order + 1 ≤ n) :
    MemLp (fun t => dyadicPilotErrorField C θ n j y m t (x, z)) 2 (sampleLaw θ n) ∧
      ∫ t, dyadicPilotErrorField C θ n j y m t (x, z) ∂sampleLaw θ n = 0 := by
  let := sampleLaw_isProbability C θ hθ n
  obtain ⟨hL2, hmean⟩ := dyadicPolynomialPilot_moment_facts C θ hθ n j x hx y m
    _ hdegree
  use hL2.sub (memLp_const _)
  unfold dyadicPilotErrorField
  rw [integral_sub (hL2.integrable (by norm_num)) (integrable_const _), hmean]
  simp

theorem admissible_dyadicPilotErrorField_point_second (C)
    [Nonempty (AnchoredIndex d C.order)] :
    ∃ D A, 0 < D ∧ 0 < A ∧ ∀ θ, Admissible C θ →
      ∀ n j L, j ≤ L → ∀ x ∈ unitCube d, ∀ z ∈ unitCube d,
      regularGridCell _ (by positivity) x =
        regularGridCell (2 ^ L) (by positivity) z →
      ∀ y, |y| ≤ C.holderBound → ∀ m,
      m + anchoredDimension d C.order + 1 ≤ n → ∀ Λ, 0 < Λ →
      Λ ≤ (n : ℝ) - (m + anchoredDimension d C.order + 1) + 1 →
      ∫ t, dyadicPilotErrorField C θ n j y m t (x, z) ^ 2 ∂sampleLaw θ n ≤
        (dyadicPilotRowCap d C.order j L * D) ^ 2 * dyadicPilotSeries C A Λ j m := by
  obtain ⟨D, A, hD, hA, hv⟩ := (by
    obtain ⟨D, A, hD, hA, h⟩ := uniform_domain_admissible_dyadic_increment_all_derivative_bound C _ C.holderBound_pos.le
    exact ⟨D, A, hD, hA, fun θ hθ => dyadicPolynomialPilot_variance_of_derivative C θ hθ D A hD hA (h C.originalDomain θ hθ)⟩ : ∃ D A, 0 < D ∧ 0 < A ∧
    ∀ θ, Admissible C θ → ∀ n j,
    ∀ x ∈ unitCube d, ∀ y, |y| ≤ C.holderBound → ∀ m,
    ∀ row,
    m + anchoredDimension d C.order + 1 ≤ n →
    ∀ Λ, 0 < Λ → Λ ≤ (n : ℝ) - (m + anchoredDimension d C.order + 1) + 1 →
      variance (dyadicPolynomialPilot C n j x y m row) (sampleLaw θ n) ≤
        ((∑ i, |row i|) * D) ^ 2 *
          ∑ t : Fin (m + anchoredDimension d C.order + 1),
            (t.val + 1).factorial *
              (A ^ 2 * (Fintype.card (incrementVariables (anchoredDimension d C.order)) *
                preconditionedPilotMomentConstant C C.order * dyadicPilotScale d j) / Λ) ^ (t.val + 1))
  use D, A, hD, hA
  intro θ hθ n j L hj x hx z hz hc y hy m hdegree Λ hΛ hΛn
  obtain ⟨hL2, hmean⟩ := dyadicPolynomialPilot_moment_facts C θ hθ n j x hx y m
    _ hdegree
  have h := hv θ hθ n j x hx y hy m (dyadicPilotRow j x z) hdegree Λ hΛ hΛn
  rw [variance_eq_integral hL2.aemeasurable, hmean] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (dyadicPilotSeries_nonneg C A Λ hΛ.le _ _)
  apply pow_le_pow_left₀ (mul_nonneg (Finset.sum_nonneg (by simp)) hD.le)
  exact mul_le_mul_of_nonneg_right (dyadicPilotRow_sum_abs_le_fine_cell (ℓ := C.order) j L hj x z hx hz hc.symm) hD.le

theorem dyadicMultilevelErrorField_point_moment_facts (C)
    [Nonempty (AnchoredIndex d C.order)] (θ) (hθ : Admissible C θ)
    (n J x) (hx : x ∈ unitCube d) (z y m)
    (hdegree : ∀ j : Fin (J + 1), m j.val + anchoredDimension d C.order + 1 ≤ n) :
    MemLp (fun t => dyadicMultilevelErrorField C θ n J y m t (x, z)) 2 (sampleLaw θ n) ∧
      ∫ t, dyadicMultilevelErrorField C θ n J y m t (x, z) ∂sampleLaw θ n = 0 := by
  let := sampleLaw_isProbability C θ hθ n
  have hf j := dyadicPilotErrorField_point_moment_facts C θ hθ n j.val x hx z y
    _ (hdegree j)
  use memLp_finsetSum _ (by simp_all)
  unfold dyadicMultilevelErrorField
  rw [integral_finsetSum Finset.univ fun j _ => (hf j).1.integrable (by norm_num)]
  simp_all

theorem dyadicPilotErrorField_weighted_integrable (C)
    [Nonempty (AnchoredIndex d C.order)] (θ) (hθ : Admissible C θ)
    (n j L) (hj : j ≤ L) (y) (hy : |y| ≤ C.holderBound) (m)
    (hdegree : m + anchoredDimension d C.order + 1 ≤ n)
    (ν)
    (hν : MemLp ν 2 (regularPairDesignMeasure θ (2 ^ L) (by positivity)))
    (t : Fin n → Observation d) :
    Integrable (fun w => ν w * dyadicPilotErrorField C θ n j y m t w)
      (regularPairDesignMeasure θ (2 ^ L) (by positivity)) := by
  let M := regularPairDesignMeasure θ (2 ^ L) (by positivity)
  let := regularPairDesignMeasure_isFinite C θ hθ (2 ^ L) (by positivity)
  let R := m + anchoredDimension d C.order + 1
  let H (w : Covariate d × Covariate d) (r : Fin R) :=
    dyadicIncrementKernel C θ j w.1 y m (dyadicPilotRow j w.1 w.2) (r.val + 1)
  let X i (z : Fin n → Observation d) :=
    incrementGlobalVector (ℓ := C.order) j (z i) - incrementGlobalMean θ j
  have hH r : Integrable (fun w => ν w • H w r) M :=
    dyadicIncrementKernel_weighted_integrable C θ hθ j y hy m _ _
      (dyadicPilotRow_field_measurable j) M _
      (dyadicPilotRowCap_nonneg _ _ _ _) ((regularPairDesignMeasure_cube_ae C θ hθ _ _).mono (by grind)) (dyadicPilotRow_pair_cap (ℓ := C.order) C θ hθ j L hj) ν hν
  have hi := integrable_finsetSum Finset.univ fun r _ =>
    FieldLiftCovariance.weighted_kernel_statistic_integrable X ν _ (hH r) t
  have heq : (fun w => ν w * dyadicPilotErrorField C θ n j y m t w) =
      fun w => ∑ r : Fin R, ν w * LiftL2.kernelStatistic (H w r) X t := by
    funext w
    unfold dyadicPilotErrorField
    rw [← dyadicPolynomialPilot_centered_global C θ hθ n j w.1 y m
      _ hdegree t]
    simp [LiftL2.centeredKernelExpansion, Finset.mul_sum]
    rfl
  measurability

theorem dyadicMultilevelErrorField_test_integral_sum (C)
    [Nonempty (AnchoredIndex d C.order)] (θ) (hθ : Admissible C θ)
    (n J L) (hJL : J ≤ L) (y) (hy : |y| ≤ C.holderBound) (m)
    (hdegree : ∀ j : Fin (J + 1), m j.val + anchoredDimension d C.order + 1 ≤ n)
    (ν)
    (hν : MemLp ν 2 (regularPairDesignMeasure θ (2 ^ L) (by positivity)))
    (t : Fin n → Observation d) :
    ∫ w, ν w * dyadicMultilevelErrorField C θ n J y m t w
      ∂regularPairDesignMeasure θ (2 ^ L) (by positivity) =
    ∑ j : Fin (J + 1), ∫ w, ν w * dyadicPilotErrorField C θ n j.val y (m j.val) t w
      ∂regularPairDesignMeasure θ (2 ^ L) (by positivity) := by
  unfold dyadicMultilevelErrorField
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum Finset.univ fun j _ =>
    dyadicPilotErrorField_weighted_integrable C θ hθ n j.val L
      (by omega) y hy _ (hdegree j) ν hν t

theorem dyadicMultilevelErrorField_test_moment_facts (C)
    [Nonempty (AnchoredIndex d C.order)] (θ) (hθ : Admissible C θ)
    (n J L) (hJL : J ≤ L) (y) (hy : |y| ≤ C.holderBound) (m)
    (hdegree : ∀ j : Fin (J + 1), m j.val + anchoredDimension d C.order + 1 ≤ n)
    (ν : Covariate d × Covariate d → ℝ)
    (hν : MemLp ν 2 (regularPairDesignMeasure θ (2 ^ L) (by positivity))) :
    MemLp (fun t => ∫ w, ν w * dyadicMultilevelErrorField C θ n J y m t w
      ∂regularPairDesignMeasure θ (2 ^ L) (by positivity)) 2 (sampleLaw θ n) ∧
    ∫ t, ∫ w, ν w * dyadicMultilevelErrorField C θ n J y m t w
      ∂regularPairDesignMeasure θ (2 ^ L) (by positivity) ∂sampleLaw θ n = 0 := by
  let := sampleLaw_isProbability C θ hθ n
  have hf j := dyadicPilotErrorField_test_moment_facts C θ hθ n j.val L
    (by omega) y hy _ (hdegree j) ν hν
  simp_rw [dyadicMultilevelErrorField_test_integral_sum C θ hθ n J L hJL y hy m hdegree ν hν]
  use memLp_finsetSum _ (by simp_all)
  rw [integral_finsetSum Finset.univ fun j _ => (hf j).1.integrable (by norm_num)]
  simp_all

theorem dyadicMultilevelErrorField_joint_measurable (C)
    [Nonempty (AnchoredIndex d C.order)] (θ) (hθ : Admissible C θ)
    (n J y m)
    (hdegree : ∀ j : Fin (J + 1), m j.val + anchoredDimension d C.order + 1 ≤ n) :
    Measurable fun t : (Fin n → Observation d) × Covariate d × Covariate d =>
      dyadicMultilevelErrorField C θ n J y m t.1 t.2 := by
  have dyadicPolynomialPilot_centered_field_measurable (j m row) (hrow : Measurable row) (hdegree : m + anchoredDimension d C.order + 1 ≤ n) : Measurable fun t : (Fin n → Observation d) × Covariate d × Covariate d =>
    dyadicPolynomialPilot C n j t.2.1 y m (row t.2) t.1 -
    incrementFinScalar _ C.densityLower C.densityUpper
      (anchoredFinTransport d C.order) y m (row t.2)
        (dyadicIncrementRawMean θ j t.2.1) := by
    let H w (r : Fin (m + anchoredDimension d C.order + 1)) :=
      dyadicIncrementKernel C θ j w.1 y m (row w) (r.val + 1)
    have hH r : Measurable fun w => H w r :=
      dyadicIncrementKernel_field_measurable C θ hθ j y m _ row hrow
    have hX i : Measurable fun z : Fin n → Observation d =>
        incrementGlobalVector (ℓ := C.order) j (z i) - incrementGlobalMean θ j :=
      ((incrementGlobalVector_measurable j).comp (measurable_pi_apply i)).sub measurable_const
    have h := centeredKernelExpansion_field_measurable H hH _ hX
    have heq : (fun t : (Fin n → Observation d) × Covariate d × Covariate d =>
        LiftL2.centeredKernelExpansion 0 (H t.2)
          (fun i z => incrementGlobalVector j (z i) - incrementGlobalMean θ j) t.1) =
        fun t => dyadicPolynomialPilot C n j t.2.1 y m (row t.2) t.1 -
          incrementFinScalar _ C.densityLower C.densityUpper
            (anchoredFinTransport d C.order) y m (row t.2)
              (dyadicIncrementRawMean θ j t.2.1) := by
      funext t
      exact dyadicPolynomialPilot_centered_global C θ hθ n j t.2.1 y m _ hdegree t.1
    measurability
  convert Finset.measurable_sum Finset.univ fun (j : Fin _) _ =>
    dyadicPolynomialPilot_centered_field_measurable j.val _
      _ (dyadicPilotRow_field_measurable j.val) (hdegree j) using 1
  rfl

def pilotModelConstants (C : ModelConstants d) :=
  { C with
    holderBound := max C.holderBound 1
    holderBound_pos := C.holderBound_pos.trans_le (le_max_left _ _) }

theorem admissible_pilotModelConstants (C)
    (θ : RegressionParameter d) (hθ : Admissible C θ) :
    Admissible (pilotModelConstants C) θ := by
  obtain ⟨hpd, hpf, hpb, hpone, ⟨F, hFeq, hFdiff, hFnorm⟩, hVlo, hVhi, herr⟩ := hθ
  exact ⟨hpd, hpf, hpb, hpone, ⟨F, hFeq, hFdiff, hFnorm.trans (ENNReal.ofReal_mono (le_max_left _ _))⟩, hVlo, hVhi, herr⟩

theorem dyadicMultilevelErrorField_envelope_test_moment_facts (C)
    [Nonempty (AnchoredIndex d C.order)] (θ) (hθ : Admissible C θ)
    (n J L) (hJL : J ≤ L) (y) (hy : |y| ≤ max C.holderBound 1) (m)
    (hdegree : ∀ j : Fin (J + 1), m j.val + anchoredDimension d C.order + 1 ≤ n)
    (ν : Covariate d × Covariate d → ℝ)
    (hν : MemLp ν 2 (regularPairDesignMeasure θ (2 ^ L) (by positivity))) :
    MemLp (fun t => ∫ w, ν w * dyadicMultilevelErrorField C θ n J y m t w
      ∂regularPairDesignMeasure θ (2 ^ L) (by positivity)) 2 (sampleLaw θ n) ∧
    ∫ t, ∫ w, ν w * dyadicMultilevelErrorField C θ n J y m t w
      ∂regularPairDesignMeasure θ (2 ^ L) (by positivity) ∂sampleLaw θ n = 0 := by
  letI : Nonempty (AnchoredIndex d (pilotModelConstants C).order) :=
    inferInstanceAs (Nonempty (AnchoredIndex d C.order))
  exact dyadicMultilevelErrorField_test_moment_facts _ θ
    (admissible_pilotModelConstants C θ hθ) n J L hJL y hy m hdegree ν hν

theorem dyadicMultilevelErrorField_envelope_weighted_integrable (C)
    [Nonempty (AnchoredIndex d C.order)] (θ) (hθ : Admissible C θ)
    (n J L) (hJL : J ≤ L) (y) (hy : |y| ≤ max C.holderBound 1) (m)
    (hdegree : ∀ j : Fin (J + 1), m j.val + anchoredDimension d C.order + 1 ≤ n)
    (ν)
    (hν : MemLp ν 2 (regularPairDesignMeasure θ (2 ^ L) (by positivity)))
    (t : Fin n → Observation d) :
    Integrable (fun w => ν w * dyadicMultilevelErrorField C θ n J y m t w)
      (regularPairDesignMeasure θ (2 ^ L) (by positivity)) := by
  letI : Nonempty (AnchoredIndex d (pilotModelConstants C).order) :=
    inferInstanceAs (Nonempty (AnchoredIndex d C.order))
  have hi j := dyadicPilotErrorField_weighted_integrable _ θ
    (admissible_pilotModelConstants C θ hθ) n j.val L (by omega)
      y hy _ (hdegree j) ν hν t
  convert integrable_finsetSum Finset.univ fun j _ => hi j using 1
  simp [dyadicMultilevelErrorField, Finset.mul_sum]
  rfl

section
open Matrix MvPolynomial
open scoped Matrix.Norms.L2Operator
theorem dyadicIncrementKernel_raw_budget_of_derivative (C)
    [Nonempty (AnchoredIndex d C.order)] (θ) (hθ : Admissible C θ)
    (D A) (hD : 0 < D) (hA : 0 < A)
    (hder : ∀ j, ∀ x ∈ unitCube d, ∀ y, |y| ≤ C.holderBound → ∀ m k,
      ∀ row,
        ‖iteratedFDeriv ℝ k (incrementFinScalar _
          C.densityLower C.densityUpper (anchoredFinTransport d C.order) y m row)
          (dyadicIncrementRawMean θ j x)‖ ≤ (∑ i, |row i|) * D * k.factorial * A ^ k) :
    ∀ n j,
      ∀ x ∈ unitCube d, ∀ y, |y| ≤ C.holderBound → ∀ m k,
      ∀ row, ∀ hk,
      ∀ Λ, 0 < Λ →
        ((k.factorial : ℝ) * Λ ^ k)⁻¹ *
          ∫ z : Fin n → Observation d,
            dyadicIncrementKernel C θ j x y m row k
              (fun i => incrementGlobalVector j (z (Fin.castLEEmb hk i))) ^ 2 ∂sampleLaw θ n ≤
          ((∑ i, |row i|) * D) ^ 2 * k.factorial *
            (A ^ 2 * (Fintype.card (incrementVariables (anchoredDimension d C.order)) *
              preconditionedPilotMomentConstant C C.order * dyadicPilotScale d j) / Λ) ^ k := by
  intro n j x hx y hy m k row hk Λ hΛ
  let := sampleLaw_isProbability C θ hθ n
  obtain ⟨hind, hmeas, hid, hL2, hmean⟩ := dyadicIncrementRawVector_sample_facts C θ hθ j x hx
  let X i (z : Fin n → Observation d) := dyadicIncrementRawVector (ℓ := C.order) j x (z i)
  let e := Fin.castLEEmb hk
  have hrow : 0 ≤ (∑ i, |row i|) * D :=
    mul_nonneg (Finset.sum_nonneg (by simp)) hD.le
  have hb := KernelMomentBounds.factorial_kernel_budget
    (iteratedFDeriv ℝ k (incrementFinScalar _
      C.densityLower C.densityUpper (anchoredFinTransport d C.order) y m row) (dyadicIncrementRawMean θ j x))
    (fun i => X _) (hind.precomp e.injective) (by fun_prop)
    (by tauto) (Fintype.card (incrementVariables (anchoredDimension d C.order)) *
    preconditionedPilotMomentConstant C C.order * dyadicPilotScale d j) _ A Λ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (preconditionedPilotMomentConstant_pos C _).le)
      (dyadicPilotScale_pos _ _).le) hrow hA.le hΛ
    (fun i => dyadicIncrementRawVector_sample_second_le C θ hθ j x hx _)
    (by grind)
  have heq : (fun z =>
      dyadicIncrementKernel C θ j x y m row k
        (fun i => incrementGlobalVector j (z (Fin.castLEEmb hk i))) ^ 2) =
      fun z => iteratedFDeriv ℝ k (incrementFinScalar _
        C.densityLower C.densityUpper (anchoredFinTransport d C.order) y m row) (dyadicIncrementRawMean θ j x)
        (fun i => X (e i) z) ^ 2 := by
    funext z
    rw [dyadicIncrementKernel_raw]
  grind

theorem dyadicPilotErrorField_test_variance_of_raw_budget (C)
    [Nonempty (AnchoredIndex d C.order)] (θ) (hθ : Admissible C θ)
    (D A) (hD : 0 < D) (hA : 0 < A)
    (hraw : ∀ n j,
      ∀ x ∈ unitCube d, ∀ y, |y| ≤ C.holderBound → ∀ m k,
      ∀ row, ∀ hk,
      ∀ Λ, 0 < Λ →
        ((k.factorial : ℝ) * Λ ^ k)⁻¹ *
          ∫ z : Fin n → Observation d,
            dyadicIncrementKernel C θ j x y m row k
              (fun i => incrementGlobalVector j (z (Fin.castLEEmb hk i))) ^ 2 ∂sampleLaw θ n ≤
          ((∑ i, |row i|) * D) ^ 2 * k.factorial *
            (A ^ 2 * (Fintype.card (incrementVariables (anchoredDimension d C.order)) *
              preconditionedPilotMomentConstant C C.order * dyadicPilotScale d j) / Λ) ^ k) :
    ∀ n j J, j ≤ J →
      ∀ y, |y| ≤ C.holderBound → ∀ m,
      m + anchoredDimension d C.order + 1 ≤ n →
      ∀ Λ, 0 < Λ → Λ ≤ (n : ℝ) - (m + anchoredDimension d C.order + 1) + 1 →
      ∀ ν,
      MemLp ν 2 (regularPairDesignMeasure θ (2 ^ J) (by positivity)) →
      variance (fun z => ∫ w, ν w * dyadicPilotErrorField C θ n j y m z w
        ∂regularPairDesignMeasure θ (2 ^ J) (by positivity)) (sampleLaw θ n) ≤
      C.densityUpper ^ 2 / dyadicPilotScale d (j - 1) *
        ((dyadicPilotRowCap d C.order j J * D) ^ 2 *
          ∑ r : Fin (m + anchoredDimension d C.order + 1),
            (r.val + 1).factorial *
              (A ^ 2 * (Fintype.card (incrementVariables (anchoredDimension d C.order)) *
                preconditionedPilotMomentConstant C C.order * dyadicPilotScale d j) / Λ) ^ (r.val + 1)) *
        ∫ w, ν w ^ 2 ∂regularPairDesignMeasure θ (2 ^ J) (by positivity) := by
  intro n j J hj y hy m hdegree Λ hΛ hΛn ν hν
  let := sampleLaw_isProbability C θ hθ n
  let M := regularPairDesignMeasure θ (2 ^ J) (by positivity)
  let := regularPairDesignMeasure_isFinite C θ hθ (2 ^ J) (by positivity)
  let R := m + anchoredDimension d C.order + 1
  let X i (z : Fin n → Observation d) := incrementGlobalVector (ℓ := C.order) j (z i)
  let H (w : Covariate d × Covariate d) (r : Fin R) :=
    dyadicIncrementKernel C θ j w.1 y m (dyadicPilotRow j w.1 w.2) (r.val + 1)
  let rowcap := dyadicPilotRowCap d C.order j J
  have hrowcap : 0 ≤ rowcap := dyadicPilotRowCap_nonneg _ _ _ _
  have hcube : ∀ᵐ w ∂M, w.1 ∈ unitCube d :=
    (regularPairDesignMeasure_cube_ae C θ hθ _ _).mono (by grind)
  have hrow := dyadicPilotRow_pair_cap (ℓ := C.order) C θ hθ j J hj
  have hHmeas r : AEStronglyMeasurable (fun w => H w r) M :=
    (dyadicIncrementKernel_field_measurable C θ hθ j y m _ _
      (dyadicPilotRow_field_measurable j)).aestronglyMeasurable
  have hH (r : Fin R) :=
    dyadicIncrementKernel_weighted_integrable C θ hθ j y hy m (r.val + 1) _
      (dyadicPilotRow_field_measurable j) M rowcap hrowcap hcube hrow ν hν
  obtain ⟨hind, hmeas, hid, hL2, hmean⟩ := incrementGlobalVector_sample_facts C θ hθ j
  let e (r : Fin R) := Fin.castLEEmb ((Nat.succ_le_of_lt r.isLt).trans hdegree)
  let Op r := FieldLiftCovariance.rawKernelOperator (e r) X hind hmeas hL2
  have hcaps (r : Fin R) :=
    dyadicIncrementKernel_field_norm_bound C θ hθ j y hy m (r.val + 1) _ M rowcap hrowcap hcube hrow
  let B r := Classical.choose (hcaps r)
  have hBpos r := (Classical.choose_spec (hcaps r)).1
  have hBcap r := (Classical.choose_spec (hcaps r)).2
  have hopcap r : ∀ᵐ w ∂M, ‖Op r (H w r)‖ ≤ ‖Op r‖ * B r := by
    filter_upwards [hBcap r] with w hw
    exact ((Op r).le_opNorm _).trans (by gcongr)
  have hblock c :
      M.real {w | dyadicPilotLabel (j - 1) w.1 = c} ≤ C.densityUpper ^ 2 / dyadicPilotScale d (j - 1) := by
    have hs : {w : Covariate d × Covariate d | dyadicPilotLabel _ w.1 = c} =
        {w | regularGridCell _ (by positivity) w.1 =
          (Fintype.equivFin _).symm c} := by
      ext w
      exact (Fintype.equivFin _).apply_eq_iff_eq_symm_apply
    rw [hs]
    exact regularPairDesignMeasure_parent_block_mass C θ hθ _ _ j _
  have hu := FieldLiftCovariance.integrated_centered_lift_variance_localized
     H ν hν hH hHmeas
    (fun w r σ v => (by
      let F := rowIncrementPolynomial _ C.densityLower C.densityUpper
        (anchoredFinTransport d C.order) y m (dyadicPilotRow j w.1 w.2)
      have hF : (fun z => eval z F) = incrementFinScalar _
          C.densityLower C.densityUpper (anchoredFinTransport d C.order) y m (dyadicPilotRow j w.1 w.2) := by
        funext z
        exact rowIncrementPolynomial_eval _ _ _ _ _ _ _ _
      simp [dyadicIncrementKernel]
      rw [← hF]
      exact (AnalyticOnNhd.eval_mvPolynomial F).analyticOn.iteratedFDeriv_comp_perm
        (fun i => incrementPilotCoordinate j w.1 _) σ : dyadicIncrementKernel C θ j w.1 y m (dyadicPilotRow j w.1 w.2) (↑r + 1) (fun i => v (σ i)) =
      dyadicIncrementKernel C θ j w.1 y m (dyadicPilotRow j w.1 w.2) (↑r + 1) v))
    X _ hdegree hind hmeas hid hL2 hmean Λ hΛ
    (by simpa [R] using hΛn)
    _ ((dyadicPilotLabel_measurable _).comp measurable_fst)
    _ (fun r => mul_nonneg (norm_nonneg (Op r)) (hBpos r).le) hopcap
    (fun r w v hv => Filter.Eventually.of_forall fun z =>
      dyadicIncrementKernel_disjoint C θ j _ (by omega) w.1 v.1 hv y y m m
        _ _ _)
    _ hblock
  let δ (r : Fin R) := ((r.val + 1).factorial * Λ ^ (r.val + 1))⁻¹
  let S w := ∑ r : Fin R, δ r * ‖Op r (H w r)‖ ^ 2
  let P := (rowcap * D) ^ 2 * ∑ r : Fin R, (r.val + 1).factorial *
    (A ^ 2 * (Fintype.card (incrementVariables (anchoredDimension d C.order)) *
      preconditionedPilotMomentConstant C C.order * dyadicPilotScale d j) / Λ) ^ (r.val + 1)
  have hSmeas : AEStronglyMeasurable S M := by
    have hm : AEStronglyMeasurable (∑ r : Fin R, fun w => δ r * ‖Op r _‖ ^ 2) M :=
      Finset.aestronglyMeasurable_sum Finset.univ fun r _ =>
        ((Op r).continuous.comp_aestronglyMeasurable (hHmeas r)).norm.pow 2 |>.const_mul (δ r)
    convert hm using 1
    funext w
    simp only [S, Finset.sum_apply]
  have hSnon (w) : 0 ≤ S w := Finset.sum_nonneg fun r _ => mul_nonneg (by positivity) (sq_nonneg _)
  have hSbound : ∀ᵐ w ∂M, S w ≤ P := by
    filter_upwards [hcube, hrow] with w hw hr
    unfold S P
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    rw [FieldLiftCovariance.raw_kernel_operator_norm_sq (e r) X hind hmeas hL2 (H w r)]
    apply (hraw n j w.1 hw y hy m _ (dyadicPilotRow j w.1 w.2)
      ((Nat.succ_le_of_lt r.isLt).trans hdegree) Λ hΛ).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_right _
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by
      have hc := preconditionedPilotMomentConstant_pos C C.order
      have hk := dyadicPilotScale_pos d j
      positivity) _))
    apply pow_le_pow_left₀ (mul_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) hD.le)
    exact mul_le_mul_of_nonneg_right hr hD.le
  have hStop := memLp_top_of_bound hSmeas P (hSbound.mono fun w hw => by
    rwa [Real.norm_eq_abs, abs_of_nonneg (hSnon w)])
  have hile := integral_mono_ae (by
    convert hν.integrable_sq.mul_of_top_right hStop using 1
    exact mul_comm _ _) (hν.integrable_sq.const_mul P)
    (hSbound.mono fun w hw => (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans_eq (mul_comm _ _))
  rw [integral_const_mul] at hile
  have hrhs : ∫ w, ν w ^ 2 * ∑ r : Fin R, δ r *
      ∫ z : Fin n → Observation d, H w r (fun i => X (e r i) z) ^ 2 ∂sampleLaw θ n ∂M =
      ∫ w, ν w ^ 2 * S w ∂M := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun w => by
      apply congrArg _
      apply Finset.sum_congr rfl
      intro r _
      rw [← FieldLiftCovariance.raw_kernel_operator_norm_sq _ X hind hmeas hL2 _]
  have herr : (fun z => ∫ w, ν w *
      LiftL2.centeredKernelExpansion 0 (H w) (fun i z => X i z - incrementGlobalMean θ j) z ∂M) =
      fun z => ∫ w, ν w * dyadicPilotErrorField C θ n j y m z w ∂M := by
    funext z
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun w => congrArg _
      (dyadicPolynomialPilot_centered_global C θ hθ n j w.1 y m _ hdegree z)
  rw [herr, hrhs] at hu
  exact hu.trans (by
    simpa only [P, mul_assoc] using mul_le_mul_of_nonneg_left hile (div_nonneg (sq_nonneg _) (dyadicPilotScale_pos _ _).le))
end

abbrev TotalDegreeIndex (d ℓ) :=
  {γ : PolynomialBox d ℓ // ∑ i, (γ i).val ≤ ℓ}

def totalDegreeSlackEquiv (d ℓ) :
    TotalDegreeIndex d ℓ ≃ {v : Option (Fin d) → ℕ // ∑ i, v i = ℓ} where
  toFun γ := ⟨fun i => i.casesOn (ℓ - ∑ j, (γ.val j).val) fun j => (γ.val j).val, by
    simpa using Nat.sub_add_cancel γ.property⟩
  invFun v := ⟨fun i => ⟨v.val (some i), by
    have hi : v.val (some i) ≤ ∑ j, v.val j :=
      Finset.single_le_sum (by simp) (Finset.mem_univ _)
    omega⟩, by
      have h := v.property
      simpa using Nat.le.intro (by simpa [Nat.add_comm] using h)⟩
  left_inv γ := by
    rfl
  right_inv v := by
    apply Subtype.ext
    funext i
    cases i with
    | none =>
      change ℓ - ∑ j, v.val _ = v.val none
      have h := v.property
      rw [Fintype.sum_option] at h
      omega
    | some i => rfl

def anchoredNonzeroEquiv (d ℓ) : AnchoredIndex d ℓ ≃
    {γ : TotalDegreeIndex d ℓ // ¬ ∑ i, (γ.val i).val = 0} where
  toFun γ := ⟨⟨γ.val, γ.property.2⟩, ne_of_gt γ.property.1⟩
  invFun γ := ⟨γ.val.val, Nat.pos_of_ne_zero γ.property, γ.val.property⟩
  left_inv γ := by rfl
  right_inv γ := by rfl

/-- The concrete feature dimension is exactly the manuscript's `q_s - 1`. -/
theorem anchoredIndex_card (d ℓ) :
    Fintype.card (AnchoredIndex d ℓ) = (d + ℓ).choose d - 1 := by
  classical
  letI : Unique {γ : TotalDegreeIndex d ℓ // (∑ i, (γ.val i).val) = 0} :=
    { default := ⟨⟨fun _ => 0, by simp⟩, by simp⟩
      uniq := fun γ => by
        apply Subtype.ext
        apply Subtype.ext
        funext i
        have hi : (γ.val.val i).val ≤ ∑ j, (γ.val.val j).val :=
          Finset.single_le_sum (f := fun j => (γ.val.val j).val)
            (by simp) (Finset.mem_univ i)
        grind }
  rw [Fintype.card_congr (anchoredNonzeroEquiv d ℓ),
    Fintype.card_subtype_compl, (by
      rw [Fintype.card_congr ((totalDegreeSlackEquiv d ℓ).trans (Sym.equivNatSumOfFintype _ ℓ).symm), Sym.card_sym_eq_choose]
      simp only [Fintype.card_option, Fintype.card_fin]
      have h : d + 1 + ℓ - 1 = d + ℓ := by omega
      have hc := Nat.choose_symm (show ℓ ≤ d + ℓ by omega)
      grind : Fintype.card (TotalDegreeIndex d ℓ) = (d + ℓ).choose d)]
  simp [Fintype.card]

section
open Matrix
theorem anchoredIndex_nonempty_of_one_lt_smoothness (C : ModelConstants d)
    (hs : 1 < C.smoothness) : Nonempty (AnchoredIndex d C.order) := anchoredIndex_nonempty C.dimension_pos (by
    by_contra h
    have hz : C.order = 0 := by omega
    have hle := C.smoothness_le_order_add_one
    simp [hz] at hle
    linarith)
end

section
open Matrix MvPolynomial
open scoped Matrix.Norms.L2Operator
def anchoredFinVector (v : AnchoredIndex d ℓ → ℝ) :
    Fin (anchoredDimension d ℓ) → ℝ := fun i => v (anchoredFinIndex i)

theorem anchoredFinVector_norm (v) :
    ‖(EuclideanSpace.equiv _ ℝ).symm (anchoredFinVector v)‖ =
      ‖(EuclideanSpace.equiv (AnchoredIndex d ℓ) ℝ).symm v‖ := by
  have he : LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin (AnchoredIndex d ℓ)) ((EuclideanSpace.equiv _ ℝ).symm v) =
      (EuclideanSpace.equiv _ ℝ).symm (anchoredFinVector v) := by
    rfl
  rw [← he]
  simp

theorem anchoredFinReindex_mulVec
    (A v) :
    anchoredFinReindex d ℓ A *ᵥ anchoredFinVector v = anchoredFinVector (A *ᵥ v) := by
  ext i
  exact (Fintype.equivFin _).symm.sum_comp
    fun γ => A _ γ * v γ

theorem anchoredFinReindex_inv
    (A) :
    (anchoredFinReindex d ℓ A)⁻¹ = anchoredFinReindex d ℓ A⁻¹ :=
  Matrix.inv_reindex _ _ A

theorem anchoredFinVector_sub (v w : AnchoredIndex d ℓ → ℝ) :
    anchoredFinVector (v - w) = anchoredFinVector v - anchoredFinVector w := rfl

theorem anchoredFinVector_smul (a : ℝ) (v : AnchoredIndex d ℓ → ℝ) :
    anchoredFinVector (a • v) = a • anchoredFinVector v := rfl

theorem dyadicFinite_increment_eq_actual (C θ) (hθ : Admissible C θ) (j x) (hx : x ∈ unitCube d) :
    (dyadicFinPilotGram θ j x)⁻¹ *ᵥ
      (dyadicFinPilotMoments θ j x false - θ.regression x • dyadicFinPilotMoments θ j x true) -
      anchoredFinTransport d ℓ *ᵥ
        (if j = 0 then 1 else dyadicFinPilotGram θ (j - 1) x)⁻¹ *ᵥ
          ((if j = 0 then 0 else dyadicFinPilotMoments θ (j - 1) x) false -
            θ.regression x • (if j = 0 then 0 else dyadicFinPilotMoments θ (j - 1) x) true) =
        anchoredFinVector (dyadicPopulationIncrement θ x j) := by
  have dyadicFinPilot_fit (j) : (dyadicFinPilotGram (ℓ := ℓ) θ j x)⁻¹ *ᵥ
    (dyadicFinPilotMoments θ j x false - θ.regression x • dyadicFinPilotMoments θ j x true) =
      anchoredFinVector (dyadicPopulationFit θ j x) := by
    have dyadicFinPilotMoments_eq_actual (t) : dyadicFinPilotMoments (ℓ := ℓ) θ j x t = anchoredFinVector
      ((dyadicKnownGram j x)⁻¹ *ᵥ if t then dyadicConstantMoment θ j x else dyadicResponseMoment θ j x) := by
      ext i
      cases t
      all_goals simp [dyadicFinPilotMoments, anchoredFinVector]
      all_goals rw [preconditionedPilotPopulation_eq_sum C θ hθ j x hx]
      all_goals simp [localPilotRow, localPilotReplaceRow, Matrix.mulVec, dotProduct,
        dyadicPilotPopulation_response C θ hθ j x hx, dyadicPilotPopulation_constant C θ hθ]
    rw [dyadicFinPilotMoments_eq_actual false,
      dyadicFinPilotMoments_eq_actual true]
    simp
    rw [← anchoredFinVector_smul, ← anchoredFinVector_sub,
      ← Matrix.mulVec_smul, ← Matrix.mulVec_sub, dyadicFinPilotGram, anchoredFinReindex_inv, anchoredFinReindex_mulVec,
      dyadicPopulationFit_preconditioner_cancels C θ hθ]
  rw [dyadicFinPilot_fit j]
  cases j with
  | zero => simp [dyadicPopulationIncrement, anchoredIncrement]
  | succ j =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel_right]
    rw [dyadicFinPilot_fit j, anchoredFinTransport, anchoredFinReindex_mulVec]
    rfl

theorem incrementFinVector_eval_population [NeZero r] (a b A B T U V y m) :
    incrementFinVector r a b T y m
      (fun i => incrementValuation A B U V ((Fintype.equivFin _).symm i)) =
        fun i => eval (incrementValuation A B U V) (incrementEntryPolynomial r a b T y m i) := by
  ext i
  simp [incrementFinVector, incrementFinPolynomial, eval_rename, Function.comp_def]

/-- Density bounds yield the actual Hermitian charts used in the inverse
approximation. Only the explicitly displayed small increment enters this
generic deterministic helper. -/
theorem anchoredNormalized_increment_error [Nonempty (AnchoredIndex d ℓ)]
    (u v p q) (hpmeas : Measurable p) (hqmeas : Measurable q)
    (a b χ ε) (ha : 0 < a) (hab : a < b)
    (hp : ∀ᵐ w ∂cubeVolume d, a ≤ p w ∧ p w ≤ b)
    (hq : ∀ᵐ w ∂cubeVolume d, a ≤ q w ∧ q w ≤ b)
    (hχ : ‖(anchoredFinSimilarityUnit (ℓ := ℓ) u).val‖ *
      ‖(anchoredFinSimilarityUnit (ℓ := ℓ) u)⁻¹.val‖ ≤ χ)
    (U V y T)
    (hδ : ‖(EuclideanSpace.equiv _ ℝ).symm
      ((anchoredFinNormalizedGram u p)⁻¹ *ᵥ (U false - y • U true) -
        T *ᵥ (anchoredFinNormalizedGram v q)⁻¹ *ᵥ (V false - y • V true))‖ ≤ ε)
    (m) :
    ‖(EuclideanSpace.equiv _ ℝ).symm
      ((fun i => eval (incrementValuation (anchoredFinNormalizedGram u p)
        (anchoredFinNormalizedGram v q) U V)
          (incrementEntryPolynomial (anchoredDimension d ℓ) a b T y m i)) -
        ((anchoredFinNormalizedGram u p)⁻¹ *ᵥ (U false - y • U true) -
          T *ᵥ (anchoredFinNormalizedGram v q)⁻¹ *ᵥ (V false - y • V true)))‖ ≤
      χ ^ 2 * b ^ (anchoredDimension d ℓ + 1) * parentInverseErrorConstant a b (anchoredDimension d ℓ) * ε *
        (m + 1 : ℕ) ^ anchoredDimension d ℓ * Real.exp (-m * exteriorTau ((a + b) / (b - a))) := by
  let Q := anchoredFinSimilarityUnit (ℓ := ℓ) u
  let R := anchoredFinSimilarityUnit (ℓ := ℓ) v
  let G := anchoredFinNormalizedGram (ℓ := ℓ) u p
  let H := anchoredFinNormalizedGram (ℓ := ℓ) v q
  have hG : matrixSimilarity Q (matrixSimilarity Q⁻¹ G) = G := by
    simp [matrixSimilarity, Matrix.mul_assoc]
  have hH : matrixSimilarity R (matrixSimilarity R⁻¹ H) = H := by
    simp [matrixSimilarity, Matrix.mul_assoc]
  have he := incrementEntryPolynomial_error a b ha hab
    (matrixSimilarity Q⁻¹ G) (matrixSimilarity R⁻¹ H) T
    (anchoredFin_similarity_isHermitian u p) (anchoredFin_similarity_isHermitian v q)
    (anchoredFin_similarity_spectrum u p hpmeas a b ha.le hp)
    (anchoredFin_similarity_spectrum v q hqmeas a b ha.le hq)
    Q R χ hχ U V y ε (by grind) m
  grind
end

theorem paperTau_pos (C : ModelConstants d) : 0 < paperTau C := by
  have hab :=
    C.densityLower_lt_one.trans C.one_lt_densityUpper
  have hl := Real.sqrt_pos.mpr C.densityLower_pos
  apply Real.log_pos
  apply (one_lt_div (sub_pos.mpr (Real.sqrt_lt_sqrt C.densityLower_pos.le hab))).mpr
  linarith

theorem paper_stretchConstant_pos (C : ModelConstants d)
    (hreg : highSmoothnessRegime C) :
    0 < stretchConstant C.smoothness d (paperTau C) :=
  stretchConstant_pos hreg.1 hreg.2 (paperTau_pos C)

section
open Matrix
open scoped Matrix.Norms.L2Operator
def incrementFinRawVector (r) (a b : ℝ) (T : Matrix (Fin r) (Fin r) ℝ)
    (response : Bool) (m : ℕ) :
    (Fin (Fintype.card (incrementVariables r)) → ℝ) → Fin r → ℝ :=
  fun x i => MvPolynomial.eval x
    (MvPolynomial.rename (Fintype.equivFin _)
      (rawIncrementEntryPolynomial r a b T response m i))

theorem incrementFinVector_affine (r a b T y m) :
    incrementFinVector r a b T y m = incrementFinRawVector r a b T false m -
      y • incrementFinRawVector r a b T true m := by
  funext x i
  simp [incrementFinVector, incrementFinPolynomial, incrementFinRawVector, (by
    unfold incrementEntryPolynomial numeratorPolynomial rawIncrementEntryPolynomial
    have he j :
        MvPolynomial.rename Sum.inl (parentInverseEntryPolynomial a b r m i j) *
          (MvPolynomial.C y * rawNumeratorPolynomial r T true j) =
        MvPolynomial.C y * (MvPolynomial.rename Sum.inl (parentInverseEntryPolynomial a b r m i j) *
          rawNumeratorPolynomial r T true j) := by ring
    simp_rw [mul_sub, he]
    rw [Finset.sum_sub_distrib, Finset.mul_sum] : incrementEntryPolynomial r a b T y m i =
    rawIncrementEntryPolynomial r a b T false m i - MvPolynomial.C y *
      rawIncrementEntryPolynomial r a b T true m i)]
end

section
open Matrix
open scoped Matrix.Norms.L2Operator
theorem anchoredFinVector_dotProduct (u v : AnchoredIndex d ℓ → ℝ) :
    anchoredFinVector u ⬝ᵥ anchoredFinVector v = u ⬝ᵥ v := (Fintype.equivFin _).symm.sum_comp
    fun γ => u γ * v γ

theorem dyadicPilotRow_dot_coefficients (j x y) (v : AnchoredIndex d ℓ → ℝ) :
    dyadicPilotRow j x y ⬝ᵥ anchoredFinVector v = dyadicAnchoredFeature j x y ⬝ᵥ v :=
  anchoredFinVector_dotProduct _ _

theorem finite_row_abs_dot_le_euclidean_norm [Fintype ι]
    (row v) :
    |row ⬝ᵥ v| ≤ (∑ i, |row i|) * ‖(EuclideanSpace.equiv ι ℝ).symm v‖ := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, |row i| * ‖(EuclideanSpace.equiv ι ℝ).symm v‖ := by
      gcongr with i
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact PiLp.norm_apply_le ((EuclideanSpace.equiv ι ℝ).symm v) i
    _ = _ := by rw [Finset.sum_mul]

def dyadicPopulationPolynomial (C : ModelConstants d) (θ j x y m) :=
  incrementFinVector _ C.densityLower C.densityUpper
    (anchoredFinTransport d C.order) y m (dyadicIncrementRawMean θ j x)

def dyadicPopulationBiasBudget (C : ModelConstants d) (J) (m : ℕ → ℕ) :=
  (2 ^ J)⁻¹ ^ (C.smoothness - 1) +
    ∑ j ∈ Finset.range (J + 1), (2 ^ j)⁻¹ ^ (C.smoothness - 1) *
      (m j + 1 : ℕ) ^ anchoredDimension d C.order * Real.exp (-m j * paperTau C)

def dyadicPopulationResidual (C θ J) (m : ℕ → ℕ) (x y : Covariate d) :=
  θ.regression y - θ.regression x - ∑ j ∈ Finset.range (J + 1),
    dyadicPilotRow j x y ⬝ᵥ dyadicPopulationPolynomial C θ j x (θ.regression x) (m j)
end

section
open Matrix
open scoped Matrix.Norms.L2Operator
def dyadicPopulationRawPolynomial (C : ModelConstants d) (θ j x t m) :=
  incrementFinRawVector _ C.densityLower C.densityUpper
    (anchoredFinTransport d C.order) t m (dyadicIncrementRawMean θ j x)

theorem dyadicPopulationPolynomial_affine (C θ j) (x : Covariate d) (y m) :
    dyadicPopulationPolynomial C θ j x y m = dyadicPopulationRawPolynomial C θ j x false m -
      y • dyadicPopulationRawPolynomial C θ j x true m := congrFun (incrementFinVector_affine _ _ _ _ y m) _
end

end NearlyMinimax
