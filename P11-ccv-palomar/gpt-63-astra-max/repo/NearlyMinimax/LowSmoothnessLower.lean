module

public import NearlyMinimax.LowSmoothnessWindows
public import NearlyMinimax.PaperGoals

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace NearlyMinimax

/-! # Actual probability laws of the low-smoothness mixture

The finite response labels encode the original real response experiment.
This file proves the law identification and transfers its risks to the
original model; it introduces no statistical risk premise.
-/

def responseIndexKernel {α : Type*} [MeasurableSpace α] (a V : ℝ)
    {F : α → ℝ} (hF : Measurable F) : Kernel α (Fin 3) where
  toFun x := ∑ y : Fin 3, ENNReal.ofReal (ternaryMass a (F x) V y) • Measure.dirac y
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    exact Finset.measurable_sum _ (fun y _ =>
      (ENNReal.measurable_ofReal.comp (ternaryMass_measurable_comp hF)).mul_const _)

section
variable {d : ℕ} {α : Type*} [MeasurableSpace α] {a V : ℝ} {F : α → ℝ} (hF : Measurable F)

theorem responseIndexKernel_apply
    (x : α) :
    responseIndexKernel a V hF x =
      ∑ y : Fin 3, ENNReal.ofReal (ternaryMass a (F x) V y) • Measure.dirac y := rfl

theorem responseIndexKernel_markov
    (ha : a ≠ 0)
    (hp : ∀ x y, 0 ≤ ternaryMass a (F x) V y) :
    IsMarkovKernel (responseIndexKernel a V hF) := by
  constructor
  intro x
  constructor
  simp only [responseIndexKernel_apply, Measure.finsetSum_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => hp x y), ternary_normalized ha]
  simp

end

/-- The genuine conditional law of all finite response labels. -/
def responseSampleIndexKernel {α : Type*} [MeasurableSpace α] (n : ℕ) (a V : ℝ)
    {F : α → ℝ} (hF : Measurable F) : Kernel (Fin n → α) (Fin n → Fin 3) where
  toFun x := ∑ y : Fin n → Fin 3,
    ENNReal.ofReal (∏ i, ternaryMass a (F (x i)) V (y i)) • Measure.dirac y
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    apply Finset.measurable_sum
    intro y _
    apply Measurable.mul_const
    apply ENNReal.measurable_ofReal.comp
    exact Finset.measurable_prod _ (fun i _ =>
      ternaryMass_measurable_comp
        (hF.comp (measurable_pi_apply i)))

section
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] (n : ℕ)
  {a V : ℝ} {F : α → ℝ} (hF : Measurable F) (ha : a ≠ 0)
  (hp : ∀ x y, 0 ≤ ternaryMass a (F x) V y)

theorem responseSampleIndexKernel_apply
    (x : Fin n → α) :
    responseSampleIndexKernel n a V hF x =
      ∑ y : Fin n → Fin 3,
        ENNReal.ofReal (∏ i, ternaryMass a (F (x i)) V (y i)) • Measure.dirac y := rfl

include ha hp

theorem responseSampleIndexKernel_markov :
    IsMarkovKernel (responseSampleIndexKernel n a V hF) := by
  constructor
  intro x
  constructor
  simp only [responseSampleIndexKernel_apply, Measure.finsetSum_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => Finset.prod_nonneg
      (fun i _ => hp (x i) (y i))), ← Fintype.prod_sum]
  simp [ternary_normalized ha]

/-- The sample kernel, with designs drawn independently, is the same law as
independent pairs from the one-observation kernel. -/
theorem responseSampleIndexKernel_joint_map :
    ((Measure.pi (fun _ : Fin n => μ)).compProd
      (responseSampleIndexKernel n a V hF)).map
      (fun z : (Fin n → α) × (Fin n → Fin 3) => fun i => (z.1 i, z.2 i)) =
      Measure.pi (fun _ : Fin n => μ.compProd (responseIndexKernel a V hF)) := by
  let _ := responseIndexKernel_markov hF ha hp
  let _ := responseSampleIndexKernel_markov n hF ha hp
  have hm : Measurable (fun z : (Fin n → α) × (Fin n → Fin 3) =>
      fun i => (z.1 i, z.2 i)) := by fun_prop
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),
    Measure.compProd_apply ((MeasurableSet.univ_pi hs).preimage hm)]
  have hinner (x : Fin n → α) :
      responseSampleIndexKernel n a V hF x
        (Prod.mk x ⁻¹' (fun z : (Fin n → α) × (Fin n → Fin 3) =>
          fun i => (z.1 i, z.2 i)) ⁻¹' Set.pi Set.univ s) =
        ∏ i, ∑ y : Fin 3, ENNReal.ofReal (ternaryMass a (F (x i)) V y) *
          (s i).indicator 1 (x i, y) := by
    simp only [responseSampleIndexKernel_apply, Measure.finsetSum_apply,
      Measure.smul_apply, smul_eq_mul]
    simp_rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hp (x i) _)]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [Measure.dirac_apply' _ (((MeasurableSet.univ_pi hs).preimage hm).preimage measurable_prodMk_left)]
    by_cases h : ∀ i, (x i, y i) ∈ s i
    · simp [Set.indicator_of_mem, h, Set.mem_pi]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [Finset.prod_mul_distrib]
      have hzero : ∏ j, (s j).indicator (1 : α × Fin 3 → ℝ≥0∞) (x j, y j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
      rw [hzero, mul_zero]
      simp [Set.indicator_of_notMem, Set.mem_pi, h]
  simp_rw [hinner]
  let G := fun i x =>
    ∑ y : Fin 3, ENNReal.ofReal (ternaryMass a (F x) V y) * (s i).indicator 1 (x, y)
  have hG : ∀ i, Measurable (G i) := fun i =>
    Finset.measurable_sum _ (fun y _ =>
      (ENNReal.measurable_ofReal.comp (ternaryMass_measurable_comp hF)).mul
        ((Measurable.indicator measurable_const (hs i)).comp (measurable_id.prodMk measurable_const)))
  change (∫⁻ x, ∏ i, G i (x i) ∂Measure.pi (fun _ : Fin n => μ)) = _
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _
    (iIndepFun_pi (fun i => (hG i).aemeasurable))
    (fun i => (hG i).comp (measurable_pi_apply i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [(measurePreserving_eval (fun _ : Fin n => μ) i).lintegral_comp (hG i),
      Measure.compProd_apply (hs i)]
  apply lintegral_congr
  intro x
  simp only [G, responseIndexKernel_apply, Measure.finsetSum_apply, Measure.smul_apply,
    Measure.dirac_apply' _ ((hs i).preimage measurable_prodMk_left), smul_eq_mul]
  rfl

end

section
variable {d n : ℕ} (a : ℝ)

/-- Encode all finite response labels as the paper's real observations. -/
def encodeDesignResponse :
    (Fin n → Covariate d) × (Fin n → Fin 3) → (Fin n → Observation d) :=
  fun z i => (z.1 i, ternaryValue a (z.2 i))

variable {a}

theorem encodeDesignResponse_measurable :
    Measurable (encodeDesignResponse (d := d) (n := n) a) := (encodeResponse_measurable a).comp measurable_swap

end

section
variable {α : Type*} [MeasurableSpace α] {d : ℕ} {n : ℕ} {a V : ℝ} {F : Covariate d → ℝ}
  {hF : Measurable F} {ha : a ≠ 0} {hp : ∀ x y, 0 ≤ ternaryMass a (F x) V y}

/-- Identification with the complete iid sample law of the original model. -/
theorem uniformTernaryParameter_sample_index_map :
    ((Measure.pi (fun _ : Fin n => cubeVolume d)).compProd
      (responseSampleIndexKernel n a V hF)).map (encodeDesignResponse a) =
      sampleLaw (uniformTernaryParameter hF ha hp) n := by
  let _ := cubeVolume_isProbability d
  let _ := responseIndexKernel_markov hF ha hp
  let _ := responseSampleIndexKernel_markov n hF ha hp
  have hsingle : MeasurePreserving
      (fun z : Covariate d × Fin 3 => (z.1, ternaryValue a z.2))
      ((cubeVolume d).compProd (responseIndexKernel a V hF))
      (observationLaw (uniformTernaryParameter hF ha hp)) :=
    ⟨measurable_fst.prodMk ((measurable_of_countable _).comp measurable_snd),
      by
        let _ := cubeVolume_isProbability d
        let _ := responseIndexKernel_markov hF ha hp
        let _ := ternaryErrorKernel_markov hF ha hp
        have hencode : Measurable (fun z : Covariate d × Fin 3 => (z.1, ternaryValue a z.2)) :=
          measurable_fst.prodMk ((measurable_of_countable _).comp measurable_snd)
        have hreal : Measurable (fun z : Covariate d × ℝ => (z.1, F z.1 + z.2)) :=
          measurable_fst.prodMk ((hF.comp measurable_fst).add measurable_snd)
        ext s hs
        rw [Measure.map_apply hencode hs, observationLaw]
        change _ = (((designLaw (uniformTernaryParameter hF ha hp)).compProd
          (ternaryErrorKernel a V hF)).map (fun z : Covariate d × ℝ => (z.1, F z.1 + z.2))) s
        rw [Measure.map_apply hreal hs]
        simp only [designLaw, uniformTernaryParameter, ENNReal.ofReal_one, withDensity_const, one_smul]
        rw [Measure.compProd_apply (hs.preimage hencode), Measure.compProd_apply (hs.preimage hreal)]
        apply lintegral_congr
        intro x
        have hSreal : MeasurableSet {u : ℝ | (x, F x + u) ∈ s} :=
          hs.preimage (measurable_const.prodMk (measurable_const.add measurable_id))
        have hSindex : MeasurableSet {y : Fin 3 | (x, ternaryValue a y) ∈ s} :=
          hs.preimage (measurable_const.prodMk (measurable_of_countable _))
        simp only [responseIndexKernel_apply, ternaryErrorKernel_apply, Measure.finsetSum_apply,
          Measure.smul_apply, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro y _
        congr 1
        change Measure.dirac y {y | (x, ternaryValue a y) ∈ s} =
          Measure.dirac (ternaryValue a y - F x) {u | (x, F x + u) ∈ s}
        rw [Measure.dirac_apply' _ hSindex, Measure.dirac_apply' _ hSreal]
        have he : F x + (ternaryValue a y - F x) = ternaryValue a y := by ring
        by_cases h : (x, ternaryValue a y) ∈ s <;> simp [Set.indicator, he, h]⟩
  let _ : IsProbabilityMeasure (observationLaw (uniformTernaryParameter hF ha hp)) := by
    rw [← hsingle.map_eq]
    infer_instance
  have h := (measurePreserving_pi _ _ (fun _ : Fin n => hsingle)).map_eq
  rw [← responseSampleIndexKernel_joint_map n hF ha hp,
    Measure.map_map] at h
  · exact h
  · apply Measurable.of_eval
    intro i
    exact (measurable_fst.prodMk ((measurable_of_countable _).comp measurable_snd)).comp
      (measurable_pi_apply i)
  fun_prop

/-- Genuine finite conditional integrals, with no density representation
assumption, equal the likelihood sums used by the score proof. -/
theorem responseSampleIndexKernel_integral
    {F : α → ℝ} {hF : Measurable F} {x : Fin n → α}
    (hp : ∀ i y, 0 ≤ ternaryMass a (F (x i)) V y)
    {H : (Fin n → Fin 3) → ℝ} :
    (∫ y, H y ∂responseSampleIndexKernel n a V hF x) =
      ∑ y, (∏ i, ternaryMass a (F (x i)) V (y i)) * H y := by
  rw [responseSampleIndexKernel_apply, integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro y _
    rw [ENNReal.toReal_ofReal (Finset.prod_nonneg (fun i _ => hp i (y i)))]
  · intro y _
    let _ := (Measure.dirac y).smul_finite
      (c := ENNReal.ofReal (∏ i, ternaryMass a (F (x i)) V (y i))) ENNReal.ofReal_ne_top
    exact Integrable.of_finite

/-- Bounded data-observable expectations in the genuine original sample law
are exactly the design-integrated finite likelihood expectations. -/
theorem uniformTernaryParameter_sample_integral
    {H : (Fin n → Observation d) → ℝ} (hH : Measurable H)
    {B : ℝ} (hB : ∀ z, |H z| ≤ B) :
    (∫ z, H z ∂sampleLaw (uniformTernaryParameter hF ha hp) n) =
      ∫ x, ∑ y : Fin n → Fin 3,
        (∏ i, ternaryMass a (F (x i)) V (y i)) * H (encodeDesignResponse a (x, y))
        ∂Measure.pi (fun _ : Fin n => cubeVolume d) := by
  let _ := cubeVolume_isProbability d
  let _ := responseSampleIndexKernel_markov n hF ha hp
  have hm := encodeDesignResponse_measurable (d := d) (n := n) (a := a)
  rw [← uniformTernaryParameter_sample_index_map,
    integral_map hm.aemeasurable hH.aestronglyMeasurable]
  have hi : Integrable (fun z => H (encodeDesignResponse a z))
      ((Measure.pi (fun _ : Fin n => cubeVolume d)).compProd
        (responseSampleIndexKernel n a V hF)) :=
    (integrable_const B).mono' (hH.comp hm).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun z => by bound))
  rw [Measure.integral_compProd hi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x =>
    responseSampleIndexKernel_integral (fun i y => hp (x i) y))

/-- Exact identification of the finite likelihood risk with the original
model's ENNReal mean-squared risk for every bounded measurable estimator. -/
theorem uniformTernaryParameter_risk_formula {n : ℕ}
    {a V : ℝ} {F : Covariate d → ℝ} {hF : Measurable F} {ha : a ≠ 0}
    {hp : ∀ x y, 0 ≤ ternaryMass a (F x) V y}
    {T : Estimator d n} {B : ℝ} (hB : ∀ z, |T.val z| ≤ B) :
    ENNReal.ofReal (∫ x, ∑ y : Fin n → Fin 3,
      (∏ i, ternaryMass a (F (x i)) V (y i)) *
        (T.val (encodeDesignResponse a (x, y)) - V) ^ 2
      ∂Measure.pi (fun _ : Fin n => cubeVolume d)) =
      meanSquaredRisk T (uniformTernaryParameter hF ha hp) := by
  let _ := cubeVolume_isProbability d
  let _ := responseSampleIndexKernel_markov n hF ha hp
  let _ : IsProbabilityMeasure (sampleLaw (uniformTernaryParameter hF ha hp) n) := by
    rw [← uniformTernaryParameter_sample_index_map]
    infer_instance
  have hm := (T.property.sub_const V).pow_const 2
  have hbound (z : Fin n → Observation d) : |(T.val z - V) ^ 2| ≤ (B + |V|) ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub (T.val z) V).trans (add_le_add (hB z) (le_refl |V|))) 2
  rw [← uniformTernaryParameter_sample_integral hm hbound]
  exact ofReal_integral_eq_lintegral_ofReal
    ((integrable_const ((B + |V|) ^ 2)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun z => by bound)))
    (Filter.Eventually.of_forall (fun z => sq_nonneg _))

end

section
variable {d n : ℕ} (C : ModelConstants d) (P : LowSmoothnessTernaryConstants C) (k : ℕ)
  (η b t : ℝ) (ξ : Fin (gridWindowCount d k) → Fin 3) (hk : 1 ≤ k)
  (hs1 : C.smoothness ≤ 1) (hb : 0 ≤ b) (hη : 0 ≤ η) (ht : t ∈ Icc (0 : ℝ) 1)
  (hfield : ((2 : ℝ) ^ d + 2) * η ≤ P.ρ) (hvariance : η ^ 2 ≤ P.ρ)
include hη ht hfield hvariance

/-- Exact risk formula for every concrete grid-prior state. -/
theorem gridPathParameter_risk_formula
    {T : Estimator d n} {B : ℝ} (hB : ∀ z, |T.val z| ≤ B) :
    ENNReal.ofReal (∫ x, ∑ y : Fin n → Fin 3,
      finiteResponseLikelihood P.a (P.v - η ^ 2 * t)
        (fun ξ i => indexedGridField η ξ (x i)) ξ y *
        (T.val (encodeDesignResponse P.a (x, y)) - (P.v - η ^ 2 * t)) ^ 2
      ∂Measure.pi (fun _ : Fin n => cubeVolume d)) =
      meanSquaredRisk T (gridPathParameter ξ hη ht hfield hvariance) := by
  have hp (x : Covariate d) (y : Fin 3) :=
    P.c_pos.le.trans ((P.path_legality η t _ ht hvariance
      ((indexedGridField_abs_bound hη ξ x).trans (by nlinarith))).2.2.1 y)
  simpa only [gridPathParameter, LowSmoothnessTernaryConstants.pathParameter,
    LowSmoothnessTernaryConstants.variancePath, finiteResponseLikelihood] using
    uniformTernaryParameter_risk_formula hB

include hk hs1 hb

/-- The prior risk contribution of every latent state is controlled by the
original bounded estimator's worst-case risk. -/
theorem gridPathParameter_finite_risk_le_worstCase
    (hscale : η = b / (k : ℝ) ^ C.smoothness)
    (hholder : ((2 : ℝ) ^ d + 68 * (2 : ℝ) ^ d * (d + 1)) * b ≤ C.holderBound)
    (T : BoundedEstimator C n) :
    ENNReal.ofReal (∫ x, ∑ y : Fin n → Fin 3,
      finiteResponseLikelihood P.a (P.v - η ^ 2 * t)
        (fun ξ i => indexedGridField η ξ (x i)) ξ y *
        (T.val.val (encodeDesignResponse P.a (x, y)) - (P.v - η ^ 2 * t)) ^ 2
      ∂Measure.pi (fun _ : Fin n => cubeVolume d)) ≤ worstCaseRisk C T.val := by
  have hB (z : Fin n → Observation d) : |T.val.val z| ≤ effectiveVarianceUpper C := by
    rw [abs_of_nonneg (C.varianceLower_pos.le.trans (T.property z).1)]
    grind
  rw [gridPathParameter_risk_formula C P k η t ξ hη ht hfield hvariance hB]
  exact le_iSup (fun θ : {θ // Admissible C θ} => meanSquaredRisk T.val θ.val)
    ⟨_, by
      change Admissible C (gridPathParameter ξ hη ht hfield hvariance)
      apply P.pathParameter_admissible_order_zero _ _ η t ht hvariance _ (by
          have ho := C.order_lt.trans_le hs1
          have hnat : C.order < 1 := by exact_mod_cast ho
          omega)
        ((2 : ℝ) ^ d * b) ((68 * (2 : ℝ) ^ d * (d + 1)) * b)
        (by positivity) (by positivity) (by linarith)
      · intro x
        refine (indexedGridField_abs_bound hη ξ x).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [hscale]
        exact div_le_self hb (Real.one_le_rpow (by exact_mod_cast hk) C.smoothness_pos.le)
      · intro x y
        rw [hscale, indexedGridField_eq]
        exact gridPriorField_holder_bound hk C.smoothness_pos.le hs1 hb⟩

omit hk hs1 hb hη ht hfield hvariance

/-- Clipped estimators have finite genuine worst-case risk, independently of
which admissible parameter realizes that risk. -/
theorem boundedEstimator_worstCaseRisk_ne_top
    (T : BoundedEstimator C n) : worstCaseRisk C T.val ≠ ∞ := by
  apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
  apply iSup_le
  intro θ
  exact boundedEstimator_risk_le_diameter C θ.property

end

section
/-! Actual augmented design--activation--response probability measures.
The conditional finite weights and scores are those of the low-smoothness
experiment. Markov normalization and all integral identities are proved. -/

set_option backward.isDefEq.respectTransparency false

section
variable {α : Type*} (m n : ℕ)

abbrev LowMixtureMarks := (Fin m → Fin 3) × (Fin n → Fin 3)

def lowMixtureWeight (a V t : ℝ)
    (f : α → (Fin m → Fin 3) → Fin n → ℝ) (x : α)
    (z : LowMixtureMarks m n) : ℝ :=
  activationProductPrior t z.1 * finiteResponseLikelihood a V (f x) z.1 z.2

theorem lowMixtureWeight_measurable [MeasurableSpace α]
    {m n : ℕ} {a V t : ℝ} {f : α → (Fin m → Fin 3) → Fin n → ℝ}
    (hf : ∀ ξ i, Measurable (fun x => f x ξ i)) {z : LowMixtureMarks m n} :
    Measurable (fun x => lowMixtureWeight m n a V t f x z) := by
  unfold lowMixtureWeight finiteResponseLikelihood
  exact (Finset.measurable_prod _ (fun i _ =>
    ternaryMass_measurable_comp (hf z.1 i))).const_mul _

end

def lowMixtureIndexKernel {α : Type*} [MeasurableSpace α]
    {m n : ℕ} (a V t : ℝ) {f : α → (Fin m → Fin 3) → Fin n → ℝ}
    (hf : ∀ ξ i, Measurable (fun x => f x ξ i)) : Kernel α (LowMixtureMarks m n) where
  toFun x := ∑ z : LowMixtureMarks m n,
    ENNReal.ofReal (lowMixtureWeight m n a V t f x z) • Measure.dirac z
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    exact Finset.measurable_sum _ (fun z _ =>
      (ENNReal.measurable_ofReal.comp (lowMixtureWeight_measurable hf)).mul_const _)

section
variable {α : Type*} [MeasurableSpace α] (μ : Measure α) {m n : ℕ} {a V t : ℝ}
  {f : α → (Fin m → Fin 3) → Fin n → ℝ} (hf : ∀ ξ i, Measurable (fun x => f x ξ i))

theorem lowMixtureIndexKernel_apply
    (x : α) :
    lowMixtureIndexKernel a V t hf x =
      ∑ z : LowMixtureMarks m n,
        ENNReal.ofReal (lowMixtureWeight m n a V t f x z) • Measure.dirac z := rfl

theorem lowMixtureWeight_nonneg {α : Type*} {m n : ℕ} {a V t : ℝ}
    {f : α → (Fin m → Fin 3) → Fin n → ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hp : ∀ x ξ i y, 0 ≤ ternaryMass a (f x ξ i) V y) {x : α} (z : LowMixtureMarks m n) :
    0 ≤ lowMixtureWeight m n a V t f x z :=
  by
    let ξ := z.1
    apply mul_nonneg
    · exact Finset.prod_nonneg (fun j _ => activation_prior_nonnegative t ht.1 ht.2 (ξ j))
    · exact Finset.prod_nonneg (fun i _ => (hp x) ξ i (z.2 i))

theorem lowMixtureIndexKernel_markov
    (ha : a ≠ 0)
    (ht : t ∈ Icc (0 : ℝ) 1) (hp : ∀ x ξ i y, 0 ≤ ternaryMass a (f x ξ i) V y) :
    IsMarkovKernel (lowMixtureIndexKernel a V t hf) := by
  constructor
  intro x
  constructor
  simp only [lowMixtureIndexKernel_apply, Measure.finsetSum_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ =>
    lowMixtureWeight_nonneg ht hp z)]
  simp only [lowMixtureWeight, Fintype.sum_prod_type]
  let f' := f x
  have finite_experiment_joint_normalized :
      ∑ ξ : Fin m → Fin 3, ∑ y : Fin n → Fin 3,
        activationProductPrior t ξ * finiteResponseLikelihood a V f' ξ y = 1 := by
    simp_rw [← Finset.mul_sum, finite_response_normalized V f' _ ha, mul_one]
    exact activation_product_prior_normalized t
  rw [finite_experiment_joint_normalized]
  simp

theorem lowMixtureIndexKernel_integral
    (ht : t ∈ Icc (0 : ℝ) 1) (hp : ∀ x ξ i y, 0 ≤ ternaryMass a (f x ξ i) V y)
    (x : α) (H : LowMixtureMarks m n → ℝ) :
    (∫ z, H z ∂lowMixtureIndexKernel a V t hf x) =
      ∑ ξ, activationProductPrior t ξ *
        ∑ y, finiteResponseLikelihood a V (f x) ξ y * H (ξ, y) := by
  rw [lowMixtureIndexKernel_apply, integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
      lowMixtureWeight, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro ξ hξ
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    have hpos : 0 ≤ activationProductPrior t ξ * finiteResponseLikelihood a V (f x) ξ y :=
      lowMixtureWeight_nonneg ht hp (ξ, y)
    rw [ENNReal.toReal_ofReal hpos]
    ring
  · intro z hz
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

variable (a V t)

def lowMixtureLaw : Measure (α × LowMixtureMarks m n) :=
  μ.compProd (lowMixtureIndexKernel a V t hf)

end

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {m n : ℕ} (a V η t : ℝ) {f : α → (Fin m → Fin 3) → Fin n → ℝ}
  {hf : ∀ ξ i, Measurable (fun x => f x ξ i)} (ha : a ≠ 0) (ht : t ∈ Icc (0 : ℝ) 1)
  (hp : ∀ x ξ i y, 0 ≤ ternaryMass a (f x ξ i) V y) {H : α × LowMixtureMarks m n → ℝ}
  (hH : Measurable H)
include hf ha ht hp

theorem lowMixtureLaw_probability :
    IsProbabilityMeasure (lowMixtureLaw μ a V t hf) := by
  let := lowMixtureIndexKernel_markov hf ha ht hp
  unfold lowMixtureLaw
  infer_instance

include hH in
theorem lowMixtureLaw_integrable_of_weighted_norm
    (hNorm : Integrable (fun x => ∑ ξ, activationProductPrior t ξ *
      ∑ y, finiteResponseLikelihood a V (f x) ξ y * |H (x, ξ, y)|) μ) :
    Integrable H (lowMixtureLaw μ a V t hf) := by
  let := lowMixtureIndexKernel_markov hf ha ht hp
  unfold lowMixtureLaw
  apply (Measure.integrable_compProd_iff hH.aestronglyMeasurable).mpr
  constructor
  · simp
  · simp_rw [lowMixtureIndexKernel_integral hf ht hp,
      Real.norm_eq_abs]
    exact hNorm

theorem lowMixtureLaw_integral
    (hH : Integrable H (lowMixtureLaw μ a V t hf)) :
    (∫ z, H z ∂lowMixtureLaw μ a V t hf) =
      ∫ x, ∑ ξ, activationProductPrior t ξ *
        ∑ y, finiteResponseLikelihood a V (f x) ξ y * H (x, ξ, y) ∂μ := by
  let := lowMixtureIndexKernel_markov hf ha ht hp
  rw [lowMixtureLaw, Measure.integral_compProd hH]
  simp_rw [lowMixtureIndexKernel_integral hf ht hp]

omit ha ht hp

variable (hf)

theorem finiteResponseLikelihood_measurable_comp
    (ξ : Fin m → Fin 3) (y : Fin n → Fin 3) :
    Measurable (fun x => finiteResponseLikelihood a V (f x) ξ y) := by
  unfold finiteResponseLikelihood
  exact Finset.measurable_prod _ (fun i _ =>
    ternaryMass_measurable_comp (hf ξ i))

def lowMixtureScore {α : Type*} {m n : ℕ} (a V η : ℝ)
    (f : α → (Fin m → Fin 3) → Fin n → ℝ) (z : α × LowMixtureMarks m n) : ℝ :=
  finiteExperimentScore a V η (f z.1) z.2.1 z.2.2

theorem lowMixtureScore_measurable :
    Measurable (lowMixtureScore a V η f) := by
  apply measurable_from_prod_countable_left
  intro z
  change Measurable (fun x => finiteExperimentScore a V η (f x) z.1 z.2)
  let ξ := z.1
  let y := z.2
  have hL := @finiteResponseLikelihood_measurable_comp _ _ m n a V f hf
  have hU (i : Fin n) : Measurable (fun x =>
      finiteResponseVarianceTerm a V (f x) ξ y i) := by
    unfold finiteResponseVarianceTerm
    exact (Finset.measurable_prod _ (fun l _ =>
      ternaryMass_measurable_comp (hf ξ l))).const_mul _
  have hD (j : Fin m) : Measurable (fun x => latentDifference j
      (fun ξ' => finiteResponseLikelihood a V (f x) ξ' y) ξ) := by
    unfold latentDifference
    exact (((hL (Function.update ξ j 2) y).const_mul (1 / 2)).add
      ((hL (Function.update ξ j 0) y).const_mul (1 / 2))).sub
        (hL (Function.update ξ j 1) y)
  unfold finiteExperimentScore finiteExperimentScoreNumerator
  fun_prop

def lowMixtureConditionalScoreEnergy {α : Type*} {m n : ℕ} (a V η t : ℝ)
    (f : α → (Fin m → Fin 3) → Fin n → ℝ) (x : α) : ℝ :=
  ∑ ξ, activationProductPrior t ξ * ∑ y,
    finiteResponseLikelihood a V (f x) ξ y *
      finiteExperimentScore a V η (f x) ξ y ^ 2

include ha ht hp

theorem lowMixtureScore_sq_integrable
    (hE : Integrable (lowMixtureConditionalScoreEnergy a V η t f) μ) :
    Integrable (fun z => lowMixtureScore a V η f z ^ 2)
      (lowMixtureLaw μ a V t hf) := by
  apply lowMixtureLaw_integrable_of_weighted_norm a V t ha ht hp
    ((lowMixtureScore_measurable a V η hf).pow_const 2)
  have heq : (fun x => ∑ ξ, activationProductPrior t ξ * ∑ y,
      finiteResponseLikelihood a V (f x) ξ y *
        |lowMixtureScore a V η f (x, ξ, y) ^ 2|) =
      lowMixtureConditionalScoreEnergy a V η t f := by
    funext x
    unfold lowMixtureConditionalScoreEnergy
    apply Finset.sum_congr rfl
    intro ξ hξ
    congr 1
    apply Finset.sum_congr rfl
    intro y hy
    rw [abs_of_nonneg (sq_nonneg _)]
    rfl
  grind

theorem lowMixtureScore_memLp_two
    (hE : Integrable (lowMixtureConditionalScoreEnergy a V η t f) μ) :
    MemLp (lowMixtureScore a V η f) 2 (lowMixtureLaw μ a V t hf) :=
  (memLp_two_iff_integrable_sq (lowMixtureScore_measurable a V η hf).aestronglyMeasurable).mpr
    (lowMixtureScore_sq_integrable a V η t hf ha ht hp hE)

omit hp

variable (n)

theorem lowMixtureScore_centered
    (hp : ∀ x ξ i y, 0 < ternaryMass a (f x ξ i) V y)
    (hE : Integrable (lowMixtureConditionalScoreEnergy a V η t f) μ) :
    (∫ z, lowMixtureScore a V η f z ∂lowMixtureLaw μ a V t hf) = 0 := by
  let := lowMixtureIndexKernel_markov hf ha ht (fun x ξ i y => (hp x ξ i y).le)
  let := @lowMixtureLaw_probability _ _ μ _ m n a V t f hf ha ht (fun x ξ i y => (hp x ξ i y).le)
  rw [lowMixtureLaw, Measure.integral_compProd
    ((lowMixtureScore_memLp_two a V η t hf ha ht
      (fun x ξ i y => (hp x ξ i y).le) hE).integrable (by norm_num))]
  have lowMixtureIndexKernel_score_centered (x : α) :
      (∫ z, lowMixtureScore a V η f (x, z)
        ∂lowMixtureIndexKernel a V t hf x) = 0 := by
    rw [lowMixtureIndexKernel_integral hf ht
      (fun x ξ i y => (hp x ξ i y).le)]
    unfold lowMixtureScore
    have hc (ξ : Fin m → Fin 3) := finite_experiment_score_centered V η (f x) ξ ha
      (fun y => Finset.prod_pos (fun i _ => hp x ξ i (y i)))
    simp [*]
  simp_rw [lowMixtureIndexKernel_score_centered]
  simp

include hp

/-- Integrate the design first in each latent state, with all integrability
hypotheses stated on genuine finite response expectations. -/
theorem lowMixtureLaw_integral_sum
    (hH : Integrable H (lowMixtureLaw μ a V t hf))
    (hξ : ∀ ξ, Integrable (fun x => ∑ y,
      finiteResponseLikelihood a V (f x) ξ y * H (x, ξ, y)) μ) :
    (∫ z, H z ∂lowMixtureLaw μ a V t hf) =
      ∑ ξ, activationProductPrior t ξ *
        ∫ x, ∑ y, finiteResponseLikelihood a V (f x) ξ y * H (x, ξ, y) ∂μ := by
  rw [lowMixtureLaw_integral a V t ha ht hp hH,
    integral_finsetSum _ (fun ξ _ => (hξ ξ).const_mul _)]
  simp_rw [integral_const_mul]

include hH

theorem lowMixtureLaw_nonneg_integral_sum
    (hnonneg : ∀ z, 0 ≤ H z)
    (hξ : ∀ ξ, Integrable (fun x => ∑ y,
      finiteResponseLikelihood a V (f x) ξ y * H (x, ξ, y)) μ) :
    (∫ z, H z ∂lowMixtureLaw μ a V t hf) =
      ∑ ξ, activationProductPrior t ξ *
        ∫ x, ∑ y, finiteResponseLikelihood a V (f x) ξ y * H (x, ξ, y) ∂μ := by
  refine lowMixtureLaw_integral_sum n a V t hf ha ht hp
    (lowMixtureLaw_integrable_of_weighted_norm a V t ha ht hp hH ?_) hξ
  have heq : (fun x => ∑ ξ, activationProductPrior t ξ * ∑ y,
      finiteResponseLikelihood a V (f x) ξ y * |H (x, ξ, y)|) =
      (fun x => ∑ ξ, activationProductPrior t ξ * ∑ y,
        finiteResponseLikelihood a V (f x) ξ y * H (x, ξ, y)) := by
    funext x
    apply Finset.sum_congr rfl
    intro ξ hξ
    congr 1
    apply Finset.sum_congr rfl
    simp [*]
  rw [heq]
  exact integrable_finsetSum _ (fun ξ _ => (hξ ξ).const_mul _)

omit hf ha ht hp hH

include hf ha ht hp

theorem lowMixtureScore_sq_integral_eq_sum
    (hξ : ∀ ξ, Integrable (fun x => ∑ y, finiteResponseLikelihood a V (f x) ξ y *
      finiteExperimentScore a V η (f x) ξ y ^ 2) μ) :
    (∫ z, lowMixtureScore a V η f z ^ 2 ∂lowMixtureLaw μ a V t hf) =
      ∑ ξ, activationProductPrior t ξ * ∫ x,
        ∑ y, finiteResponseLikelihood a V (f x) ξ y *
          finiteExperimentScore a V η (f x) ξ y ^ 2 ∂μ := by
  apply lowMixtureLaw_integral_sum n a V t hf ha ht hp
    (lowMixtureScore_sq_integrable a V η t hf ha ht hp
      (integrable_finsetSum _ (fun ξ _ => (hξ ξ).const_mul _)))
  exact hξ
end

/-! The design-integrated derivative for the paper's actual grid prior. -/

section
variable (d k n : ℕ) (a v η t : ℝ) (T : (Fin n → Covariate d) → (Fin n → Fin 3) → ℝ)
  (hη : 0 ≤ η) (x : Fin n → Covariate d)

def gridSampleField :
    (Fin (gridWindowCount d k) → Fin 3) → Fin n → ℝ :=
  fun ξ i => indexedGridField η ξ (x i)

variable {d n}

theorem gridSampleField_measurable :
    Measurable (gridSampleField d k n η) := by
  apply measurable_pi_lambda
  intro ξ
  apply measurable_pi_lambda
  intro i
  exact (indexedGridField_continuous η ξ).measurable.comp
    (show Measurable (fun x : Fin n → Covariate d => x i) from measurable_pi_apply i)

include hη in
theorem gridSampleField_norm_le : ‖gridSampleField d k n η x‖ ≤ (2 : ℝ) ^ d * η := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro ξ
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simpa only [gridSampleField, Real.norm_eq_abs] using indexedGridField_abs_bound hη ξ (x i)

def gridMixtureExpectation : ℝ :=
  ∫ x, finiteExperimentExpectation a v η t
    (gridSampleField d k n η x) (T x) ∂Measure.pi (fun _ : Fin n => cubeVolume d)

def gridMixtureScoreObservable : ℝ :=
  ∑ ξ, activationProductPrior t ξ * ∑ y,
    finiteResponseLikelihood a (v - η ^ 2 * t)
      (gridSampleField d k n η x) ξ y * T x y *
    finiteExperimentScore a (v - η ^ 2 * t) η
      (gridSampleField d k n η x) ξ y

end

section
variable {d : ℕ} {C : ModelConstants d} {P : LowSmoothnessTernaryConstants C} {k n : ℕ}
  {η t M : ℝ} (hη : 0 ≤ η) (ht : t ∈ Icc (0 : ℝ) 1) (hfield : ((2 : ℝ) ^ d + 2) * η ≤ P.ρ)
  (hvariance : η ^ 2 ≤ P.ρ) (T : (Fin n → Covariate d) → (Fin n → Fin 3) → ℝ)
  (hT : Measurable T)
  (hTBound : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => cubeVolume d), ‖T x‖ ≤ M)
include hη ht hfield hvariance

theorem grid_response_likelihood_pos
    (x : Fin n → Covariate d) (ξ : Fin (gridWindowCount d k) → Fin 3) (y : Fin n → Fin 3) :
    0 < finiteResponseLikelihood P.a (P.v - η ^ 2 * t)
      (gridSampleField d k n η x) ξ y := by
  unfold finiteResponseLikelihood
  apply Finset.prod_pos
  intro i _
  have hAbs :=
    (indexedGridField_abs_bound hη ξ (x i)).trans (by nlinarith)
  exact P.c_pos.trans_le ((P.path_legality η t _ ht hvariance hAbs).2.2.1 (y i))

include hT hTBound

/-- The actual grid-prior mean has the exact integrated score derivative.
Every domination, measurability, and positivity requirement follows from
the grid construction and the original ternary legality neighborhood. -/
theorem grid_mixture_expectation_hasDerivAt :
    Integrable (gridMixtureScoreObservable k P.a P.v η t T)
        (Measure.pi (fun _ : Fin n => cubeVolume d)) ∧
      HasDerivAt (fun u => gridMixtureExpectation k P.a P.v η u T)
        (∫ x, gridMixtureScoreObservable k P.a P.v η t T x
          ∂Measure.pi (fun _ : Fin n => cubeVolume d)) t := by
  let _ := cubeVolume_isProbability d
  exact finite_experiment_integrated_score_hasDerivAt
    (gridSampleField_measurable k η) hT
    (Filter.Eventually.of_forall (gridSampleField_norm_le k η hη)) hTBound
    (Filter.Eventually.of_forall (grid_response_likelihood_pos hη ht hfield hvariance))

omit hη ht hfield hvariance hT hTBound

include hη hfield hvariance hT hTBound

/-- The score-observable derivative along the actual probability path is
interval integrable, with no regularity assumption on the bounded observable. -/
theorem grid_mixture_score_observable_intervalIntegrable :
    IntervalIntegrable (fun t => ∫ x, gridMixtureScoreObservable k P.a P.v η t T x
      ∂Measure.pi (fun _ : Fin n => cubeVolume d)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1)
  have grid_mixture_raw_derivative_continuous :
      Continuous (fun t => ∫ x, finiteExperimentRawDerivative P.a P.v η t
        (gridSampleField d k n η x) (T x) ∂Measure.pi (fun _ : Fin n => cubeVolume d)) := by
    let _ := cubeVolume_isProbability d
    exact finite_experiment_integrated_raw_derivative_continuous (gridSampleField_measurable k η) hT
      (Filter.Eventually.of_forall (gridSampleField_norm_le k η hη)) hTBound
  apply grid_mixture_raw_derivative_continuous.continuousOn.congr
  intro t ht
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  exact (finite_experiment_raw_derivative_eq_score
    (grid_response_likelihood_pos hη ht hfield hvariance x)).symm

end

/-! Measurability and integrated square-root score budget for the actual grid path. -/

section
variable (d k n : ℕ) (a v η : ℝ)

theorem grid_full_score_energy_joint_measurable
    (ξ : Fin (gridWindowCount d k) → Fin 3) :
    Measurable (fun z : ℝ × (Fin n → Covariate d) =>
      gridFullScoreEnergy n a (v - η ^ 2 * z.1) η ξ z.2) := by
  let f : (ℝ × (Fin n → Covariate d)) →
      (Fin (gridWindowCount d k) → Fin 3) → Fin n → ℝ :=
    fun z => latentRegression η (fun _ => 0) (gridSampleWeights k z.2)
  have hV : Measurable (fun z : ℝ × (Fin n → Covariate d) => v - η ^ 2 * z.1) := by fun_prop
  have hf (ξ' : Fin (gridWindowCount d k) → Fin 3) (i : Fin n) :
      Measurable (fun z => f z ξ' i) := by
    have hDesign : Measurable (fun z : ℝ × (Fin n → Covariate d) => z.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    simpa only [f, grid_latent_regression_eq, Function.comp_def] using (indexedGridField_continuous η ξ').measurable.comp hDesign
  have hq (ξ' : Fin (gridWindowCount d k) → Fin 3) (i : Fin n) (y : Fin 3) :
      Measurable (fun z => ternaryMass a (f z ξ' i) (v - η ^ 2 * z.1) y) := by
    have hComp := (ternaryMass_joint_continuous a y).measurable.comp ((hf ξ' i).prodMk hV)
    fun_prop
  have hL (ξ' : Fin (gridWindowCount d k) → Fin 3) (y : Fin n → Fin 3) :
      Measurable (fun z => finiteResponseLikelihood a
        (v - η ^ 2 * z.1) (f z) ξ' y) :=
    Finset.measurable_prod _ (fun i _ => hq ξ' i (y i))
  have hR (y : Fin n → Fin 3) :
      Measurable (fun z => finiteExperimentScore a
        (v - η ^ 2 * z.1) η (f z) ξ y) :=
    ((Finset.measurable_sum _ (fun j _ => (((hL (Function.update ξ j 2) y).const_mul (1 / 2)).add
        ((hL (Function.update ξ j 0) y).const_mul (1 / 2))).sub (hL (Function.update ξ j 1) y))).sub
      ((Finset.measurable_sum _ (fun i _ => (Finset.measurable_prod _ (fun l _ => hq ξ l (y l))).const_mul _)).const_mul (η ^ 2))).div (hL ξ y)
  exact Finset.measurable_sum _ (fun y _ => (hL ξ y).mul ((hR y).pow_const 2))

end

def gridUniformScoreBudget {d : ℕ} {C : ModelConstants d}
    (P : LowSmoothnessTernaryConstants C) (k n : ℕ) (η : ℝ) : ℝ :=
  (40 : ℝ) ^ d * ternaryScoreExponentialConstant P.a P.ρ P.c ^ 2 *
    Real.exp (ternaryScoreExponentialConstant P.a P.ρ P.c) * n ^ 2 * η ^ 4 / (k : ℝ) ^ d

section
variable {d : ℕ} {C : ModelConstants d} {P : LowSmoothnessTernaryConstants C} {k n : ℕ}
  {η : ℝ} (hk : 1 ≤ k) (hη : 0 ≤ η) (hfield : ((2 : ℝ) ^ d + 2) * η ≤ P.ρ)
  (hvariance : η ^ 2 ≤ P.ρ) (hmean : n * (2 / (k : ℝ)) ^ d ≤ 1)
include hk hη hfield hvariance hmean

theorem grid_sqrt_score_energy_intervalIntegrable :
    IntervalIntegrable (fun t => Real.sqrt (gridPriorScoreEnergy d k n P.a P.v η t)) volume 0 1 := by
  have hMeas : Measurable (fun t => Real.sqrt (gridPriorScoreEnergy d k n P.a P.v η t)) :=
    Real.continuous_sqrt.measurable.comp (by
        let _ := cubeVolume_isProbability d
        unfold gridPriorScoreEnergy
        apply Finset.measurable_sum
        intro ξ _
        exact (continuous_iff_continuousAt.mpr (fun t =>
          (activation_product_prior_hasDerivAt t ξ).continuousAt)).measurable.mul
          ((grid_full_score_energy_joint_measurable d k n P.a P.v η
            ξ).stronglyMeasurable.integral_prod_right'
            (ν := Measure.pi (fun _ : Fin n => cubeVolume d))).measurable)
  have hI : IntegrableOn (fun t => Real.sqrt (gridPriorScoreEnergy d k n P.a P.v η t)) (Icc 0 1) volume := by
    apply Integrable.of_bound hMeas.aestronglyMeasurable (Real.sqrt (gridUniformScoreBudget P k n η))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (grid_prior_score_energy_bound C P k n η t hk hη ht hfield hvariance hmean)
  apply IntegrableOn.intervalIntegrable
  simp [*]

theorem grid_sqrt_score_energy_integral_le_one
    (hbudget : gridUniformScoreBudget P k n η ≤ 1) :
    (∫ t in (0 : ℝ)..1, Real.sqrt (gridPriorScoreEnergy d k n P.a P.v η t)) ≤ 1 := by
  have grid_sqrt_score_energy_integral_le :
      (∫ t in (0 : ℝ)..1, Real.sqrt (gridPriorScoreEnergy d k n P.a P.v η t)) ≤
        Real.sqrt (gridUniformScoreBudget P k n η) := by
    have hInt := grid_sqrt_score_energy_intervalIntegrable hk hη hfield hvariance hmean
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hInt
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => Real.sqrt (gridUniformScoreBudget P k n
          η))
          volume 0 1)
        (fun t ht => Real.sqrt_le_sqrt (grid_prior_score_energy_bound C P k n η t hk hη ht hfield hvariance
          hmean))
  apply grid_sqrt_score_energy_integral_le.trans
  simp [*]

end

section
/-! Genuine original-model prior risk and centered score bounds for the grid experiment. -/

set_option backward.isDefEq.respectTransparency false

section
variable (d k n : ℕ) (a v η t : ℝ)

theorem gridSampleField_coordinate_measurable
    (ξ : Fin (gridWindowCount d k) → Fin 3) (i : Fin n) :
    Measurable (fun x => gridSampleField d k n η x ξ i) :=
  (measurable_pi_apply i).comp ((measurable_pi_apply ξ).comp
    (gridSampleField_measurable k η))

def gridMixtureLaw :
    Measure ((Fin n → Covariate d) × LowMixtureMarks (gridWindowCount d k) n) :=
  lowMixtureLaw (Measure.pi (fun _ : Fin n => cubeVolume d))
    a (v - η ^ 2 * t) t
    (gridSampleField_coordinate_measurable d k n η)

def gridMixtureScore :
    (Fin n → Covariate d) × LowMixtureMarks (gridWindowCount d k) n → ℝ :=
  lowMixtureScore a (v - η ^ 2 * t) η (gridSampleField d k n η)

end

section
variable {d n : ℕ} (k : ℕ) (a : ℝ) (T : Estimator d n)

def gridLiftedObservable :
    (Fin n → Covariate d) × LowMixtureMarks (gridWindowCount d k) n → ℝ :=
  fun z => T.val (encodeDesignResponse a (z.1, z.2.2))

theorem gridLiftedObservable_measurable : Measurable (gridLiftedObservable k a T) :=
  (T.property.comp (encodeDesignResponse_measurable)).comp
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))

end

theorem gridSampleField_eq_latent (d k n : ℕ) (η : ℝ) (x : Fin n → Covariate d) :
    gridSampleField d k n η x =
      latentRegression η (fun _ => 0) (gridSampleWeights k x) := by
  funext ξ i
  exact (grid_latent_regression_eq k η x ξ i).symm

section
variable {d : ℕ} (C : ModelConstants d) (P : LowSmoothnessTernaryConstants C) (k n : ℕ)
  (η t : ℝ) (hη : 0 ≤ η) (ht : t ∈ Icc (0 : ℝ) 1) (hfield : ((2 : ℝ) ^ d + 2) * η ≤ P.ρ)
  (hvariance : η ^ 2 ≤ P.ρ)
include hη ht hfield hvariance

theorem gridMixtureConditionalEnergy_integrable :
    Integrable (lowMixtureConditionalScoreEnergy P.a
      (P.v - η ^ 2 * t) η t (gridSampleField d k n η))
      (Measure.pi (fun _ : Fin n => cubeVolume d)) := by
  unfold lowMixtureConditionalScoreEnergy
  have hξ (ξ : Fin (gridWindowCount d k) → Fin 3) :=
    (grid_full_score_energy_integrable C P k n η t ξ hη ht hfield hvariance).const_mul
      (activationProductPrior t ξ)
  dsimp only [gridFullScoreEnergy] at hξ
  simpa only [gridFullScoreEnergy,
    LowSmoothnessTernaryConstants.variancePath, gridSampleField_eq_latent] using
    integrable_finsetSum (Finset.univ : Finset (Fin (gridWindowCount d k) → Fin 3)) (fun ξ _ => hξ ξ)

theorem grid_mixture_probability :
    IsProbabilityMeasure (gridMixtureLaw d k n P.a P.v η t) := by
  let _ := cubeVolume_isProbability d
  exact lowMixtureLaw_probability _ _ _ P.a_pos.ne' ht
    (fun x ξ i y => (grid_response_positive C P k n η t ξ x hη ht hfield hvariance i y).le)

theorem grid_mixture_score_memLp :
    MemLp (gridMixtureScore d k n P.a P.v η t) 2
      (gridMixtureLaw d k n P.a P.v η t) := by
  let _ := cubeVolume_isProbability d
  exact lowMixtureScore_memLp_two _ _ _ _ _ P.a_pos.ne' ht
    (fun x ξ i y => (grid_response_positive C P k n η t ξ x hη ht hfield hvariance i y).le)
    (gridMixtureConditionalEnergy_integrable C P k n η t hη ht hfield hvariance)

end

variable {d n : ℕ} (C : ModelConstants d) (P : LowSmoothnessTernaryConstants C) (k : ℕ)
  (a v η b t : ℝ) (hk : 1 ≤ k) (hs1 : C.smoothness ≤ 1) (hb : 0 ≤ b) (hη : 0 ≤ η)
  (ht : t ∈ Icc (0 : ℝ) 1) (hfield : ((2 : ℝ) ^ d + 2) * η ≤ P.ρ)
  (hvariance : η ^ 2 ≤ P.ρ) (hscale : η = b / (k : ℝ) ^ C.smoothness)
  (hholder : ((2 : ℝ) ^ d + 68 * (2 : ℝ) ^ d * (d + 1)) * b ≤ C.holderBound)
  (hmean : n * (2 / (k : ℝ)) ^ d ≤ 1) (hbudget : gridUniformScoreBudget P k n η ≤ 1)
  (T : BoundedEstimator C n)
include hη ht hfield hvariance in
theorem grid_lifted_observable_memLp :
    MemLp (gridLiftedObservable k P.a T.val) 2 (gridMixtureLaw d k n P.a P.v η t) := by
  let _ := grid_mixture_probability C P k n η t hη ht hfield hvariance
  apply MemLp.of_bound (gridLiftedObservable_measurable k P.a T.val).aestronglyMeasurable
    (effectiveVarianceUpper C)
  apply Filter.Eventually.of_forall
  intro z
  change |T.val.val (encodeDesignResponse P.a (z.1, z.2.2))| ≤ effectiveVarianceUpper C
  rw [abs_of_nonneg (C.varianceLower_pos.le.trans (T.property _).1)]
  grind

def gridStateRisk (T : Estimator d n)
    (ξ : Fin (gridWindowCount d k) → Fin 3) (x : Fin n → Covariate d) : ℝ :=
  ∑ y : Fin n → Fin 3, finiteResponseLikelihood a
    (v - η ^ 2 * t) (gridSampleField d k n η x) ξ y *
      (T.val (encodeDesignResponse a (x, y)) - (v - η ^ 2 * t)) ^ 2

include hη ht hfield hvariance

theorem grid_state_risk_integrable
    (ξ : Fin (gridWindowCount d k) → Fin 3) :
    Integrable (gridStateRisk k P.a P.v η t T.val ξ)
      (Measure.pi (fun _ : Fin n => cubeVolume d)) := by
  let _ := cubeVolume_isProbability d
  let V := P.v - η ^ 2 * t
  let B := (effectiveVarianceUpper C + |V|) ^ 2
  have hp (x : Fin n → Covariate d) (y : Fin n → Fin 3) :=
    (grid_response_likelihood_pos hη ht hfield hvariance x ξ y).le
  have hb (z : Fin n → Observation d) : (T.val.val z - V) ^ 2 ≤ B := by
    have hab : |T.val.val z| ≤ effectiveVarianceUpper C := by
      rw [abs_of_nonneg (C.varianceLower_pos.le.trans (T.property z).1)]
      grind
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub (T.val.val z) V).trans (add_le_add hab (le_refl |V|))) 2
  have hm : Measurable (gridStateRisk k P.a P.v η t T.val ξ) := by
    apply Finset.measurable_sum
    intro y _
    exact (finiteResponseLikelihood_measurable_comp _ _
      (gridSampleField_coordinate_measurable d k n η) ξ y).mul
      (((T.val.property.comp (encodeDesignResponse_measurable)).comp
        (measurable_id.prodMk measurable_const)).sub_const V |>.pow_const 2)
  apply (integrable_const B).mono' hm.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  have hnn : 0 ≤ gridStateRisk k P.a P.v η t T.val ξ x :=
    Finset.sum_nonneg (fun y _ => mul_nonneg (hp x y) (sq_nonneg _))
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  apply LE.le.trans_eq (Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hb _) (hp x y)))
  rw [← Finset.sum_mul, finite_response_normalized _ _ _ P.a_pos.ne', one_mul]

include hk hs1 hb hscale hholder

def gridEncodedObservable (T : Estimator d n) :
    (Fin n → Covariate d) → (Fin n → Fin 3) → ℝ :=
  fun x y => T.val (encodeDesignResponse a (x, y))

omit hk hs1 hb hη ht hfield hvariance hscale hholder

theorem gridEncodedObservable_norm_le
    (x : Fin n → Covariate d) :
    ‖gridEncodedObservable a T.val x‖ ≤ effectiveVarianceUpper C := by
  apply (pi_norm_le_iff_of_nonneg
    (C.varianceLower_pos.le.trans (effective_variance_interval_nondegenerate C).le)).mpr
  intro y
  change |T.val.val (encodeDesignResponse a (x, y))| ≤ effectiveVarianceUpper C
  rw [abs_of_nonneg (C.varianceLower_pos.le.trans (T.property _).1)]
  grind

include hη ht hfield hvariance

omit ht
include hk hs1 hb hscale hholder hmean hbudget

/-- The complete actual-model score argument. All latent states obey the
original Hölder/moment class and all score and risk identities are derived. -/
theorem grid_prior_boundedEstimator_separation :
    η ^ 2 ≤ 3 * Real.sqrt ((worstCaseRisk C T.val).toReal) := by
  let r := Real.sqrt ((worstCaseRisk C T.val).toReal)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hT : Measurable (gridEncodedObservable P.a T.val) := by
    apply Measurable.of_eval
    intro y
    exact (T.val.property.comp (@encodeDesignResponse_measurable _ _ P.a)).comp
      (measurable_id.prodMk measurable_const)
  have hTB : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => cubeVolume d),
      ‖gridEncodedObservable P.a T.val x‖ ≤ effectiveVarianceUpper C :=
    Filter.Eventually.of_forall (gridEncodedObservable_norm_le C P.a T)
  have hderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    (@grid_mixture_expectation_hasDerivAt _ C P k n η t (effectiveVarianceUpper C)
      hη ht hfield hvariance _ hT hTB).2
  have hris (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (∫ z, (gridLiftedObservable k P.a T.val z - (P.v - η ^ 2 * t)) ^ 2
        ∂gridMixtureLaw d k n P.a P.v η t) ≤ r ^ 2 := by
    rw [Real.sq_sqrt ENNReal.toReal_nonneg]
    let _ := cubeVolume_isProbability d
    have hξ (ξ : Fin (gridWindowCount d k) → Fin 3) :=
      grid_state_risk_integrable C P k η t hη ht hfield hvariance T ξ
    unfold gridMixtureLaw
    rw [@lowMixtureLaw_nonneg_integral_sum
      _ _ (Measure.pi (fun _ : Fin n => cubeVolume d)) _ (gridWindowCount d k) n
      P.a (P.v - η ^ 2 * t) t (gridSampleField d k n η)
      (gridSampleField_coordinate_measurable d k n η) P.a_pos.ne' ht
      (fun x ξ i y => (grid_response_positive C P k n η t ξ x hη ht hfield hvariance i y).le)
      _ ((gridLiftedObservable_measurable k P.a T.val).sub_const _ |>.pow_const 2)
      (fun _ => sq_nonneg _) hξ]
    trans ∑ ξ : Fin (gridWindowCount d k) → Fin 3,
      @activationProductPrior (gridWindowCount d k) t ξ * (worstCaseRisk C T.val).toReal
    · apply Finset.sum_le_sum
      intro ξ _
      apply mul_le_mul_of_nonneg_left
      · apply (ENNReal.ofReal_le_iff_le_toReal (boundedEstimator_worstCaseRisk_ne_top C T)).mp
        exact gridPathParameter_finite_risk_le_worstCase C P k η b t ξ hk hs1 hb hη ht
          hfield hvariance hscale hholder T
      · exact Finset.prod_nonneg (fun j _ => activation_prior_nonnegative t ht.1 ht.2 (ξ j))
    rw [← Finset.sum_mul, activation_product_prior_normalized, one_mul]
  have hderivBound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |(fun t => ∫ x,
      @gridMixtureScoreObservable d k n P.a P.v η t (gridEncodedObservable P.a T.val) x
      ∂Measure.pi (fun _ : Fin n => cubeVolume d)) t| ≤ r * (fun t => Real.sqrt (gridPriorScoreEnergy d k n P.a P.v η t)) t := by
    let _ := grid_mixture_probability C P k n η t hη ht hfield hvariance
    have h := @probability_score_bound _ _ (gridMixtureLaw d k n P.a P.v η t)
      _ (gridLiftedObservable k P.a T.val) (gridMixtureScore d k n P.a P.v η t)
      (P.v - η ^ 2 * t) r
      (grid_lifted_observable_memLp C P k η t hη ht hfield hvariance T)
      (grid_mixture_score_memLp C P k n η t hη ht hfield hvariance) hr
      (by
        let _ := cubeVolume_isProbability d
        exact @lowMixtureScore_centered _ _ _ _ _ _ _ _ _ _ _ _ P.a_pos.ne' ht
          (fun x ξ i y => grid_response_positive C P k n η t ξ x hη ht hfield hvariance i y)
          (gridMixtureConditionalEnergy_integrable C P k n η t hη ht hfield hvariance)) (hris t ht)
    have grid_mixture_score_energy :
        (∫ z, (gridMixtureScore d k n P.a P.v η t z) ^ 2
          ∂gridMixtureLaw d k n P.a P.v η t) = gridPriorScoreEnergy d k n P.a P.v η t := by
      let _ := cubeVolume_isProbability d
      simpa only [gridMixtureScore, gridMixtureLaw, gridPriorScoreEnergy,
        gridFullScoreEnergy, LowSmoothnessTernaryConstants.variancePath,
        gridSampleField_eq_latent] using @lowMixtureScore_sq_integral_eq_sum
          _ _ (Measure.pi (fun _ : Fin n => cubeVolume d)) _ (gridWindowCount d k) n
          P.a (P.v - η ^ 2 * t) η t (gridSampleField d k n η)
          (gridSampleField_coordinate_measurable d k n η) P.a_pos.ne' ht
          (fun x ξ i y => (grid_response_positive C P k n η t ξ x hη ht hfield hvariance i y).le)
          (fun ξ => (grid_full_score_energy_integrable C P k n η t ξ hη ht hfield hvariance).congr (Filter.Eventually.of_forall (fun x => by
            simp only [gridFullScoreEnergy, LowSmoothnessTernaryConstants.variancePath,
              gridSampleField_eq_latent])))
    have grid_mixture_score_observable_eq :
        (∫ z, gridLiftedObservable k P.a T.val z * gridMixtureScore d k n P.a P.v η t z
          ∂gridMixtureLaw d k n P.a P.v η t) =
          ∫ x, gridMixtureScoreObservable k P.a P.v η t (gridEncodedObservable P.a T.val) x
            ∂Measure.pi (fun _ : Fin n => cubeVolume d) := by
      let _ := cubeVolume_isProbability d
      simpa only [gridLiftedObservable, gridMixtureScore, gridMixtureLaw,
        gridMixtureScoreObservable, gridEncodedObservable, lowMixtureScore, Pi.mul_apply, mul_assoc,
        LowSmoothnessTernaryConstants.variancePath, gridSampleField] using
        lowMixtureLaw_integral P.a (P.v - η ^ 2 * t) t (f := gridSampleField d k n η) P.a_pos.ne' ht
          (fun x ξ i y => (grid_response_positive C P k n η t ξ x hη ht hfield hvariance i y).le)
            ((grid_lifted_observable_memLp C P k η t hη ht hfield hvariance T).integrable_mul
              (grid_mixture_score_memLp C P k n η t hη ht hfield hvariance))
    rw [grid_mixture_score_observable_eq,
      grid_mixture_score_energy] at h
    exact h
  have hbias (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |(fun t => gridMixtureExpectation k P.a P.v η t (gridEncodedObservable P.a T.val)) t - (P.v - η ^ 2 * t)| ≤ r := by
    let _ := grid_mixture_probability C P k n η t hη ht hfield hvariance
    have h := probability_mean_error_le
      (grid_lifted_observable_memLp C P k η t hη ht hfield hvariance T) hr (hris t ht)
    have grid_mixture_mean_eq :
        (∫ z, gridLiftedObservable k P.a T.val z ∂gridMixtureLaw d k n P.a P.v η t) =
          gridMixtureExpectation k P.a P.v η t (gridEncodedObservable P.a T.val) := by
      let _ := cubeVolume_isProbability d
      let _ := grid_mixture_probability C P k n η t hη ht hfield hvariance
      exact lowMixtureLaw_integral P.a (P.v - η ^ 2 * t) t P.a_pos.ne' ht
        (fun x ξ i y => (grid_response_positive C P k n η t ξ x hη ht hfield hvariance i y).le)
          ((grid_lifted_observable_memLp C P k η t hη ht hfield hvariance T).integrable
            (by norm_num))
    rw [grid_mixture_mean_eq] at h
    exact h
  have hsep := path_separation_le (by norm_num : (0 : ℝ) ≤ 1) hderiv
    (grid_mixture_score_observable_intervalIntegrable
      hη hfield hvariance _ hT hTB)
    (grid_sqrt_score_energy_intervalIntegrable hk hη hfield hvariance hmean)
    hderivBound (hbias 0 (by norm_num)) (hbias 1 (by norm_num))
  have hscoreBudget := grid_sqrt_score_energy_integral_le_one hk hη hfield
    hvariance hmean hbudget
  have he : |(P.v - η ^ 2 * 1) - (P.v - η ^ 2 * 0)| = η ^ 2 := by
    simp [abs_of_nonneg (sq_nonneg η)]
  nlinarith

end

section
/-! # The actual nonparametric low-smoothness lower bound

A concrete globally Hölder tent-window prior supplies admissible states in
original Model, its complete sample probability experiment, and a derived
score budget. Numeric grid rounding gives the paper's nonparametric rate.
-/

set_option backward.isDefEq.respectTransparency false

/-- The nonparametric low-smoothness minimax lower bound for all sample sizes
n≥1, proved in the original regression experiment without a rate premise. -/
theorem low_smoothness_nonparametric_minimax_lower {d : ℕ} {C : ModelConstants d}
    (hs1 : C.smoothness ≤ 1) (hd : 4 * C.smoothness ≤ (d : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (c * (n : ℝ) ^ (-4 * C.smoothness / ((d : ℝ) + 4 * C.smoothness))) ≤
        minimaxRMS C n := by
  obtain ⟨G⟩ := lowSmoothnessPriorConstants_exists C
  refine ⟨G.b ^ 2 / (3 * (5 : ℝ) ^ (2 * C.smoothness)),
    div_pos (pow_pos G.b_pos 2) (mul_pos (by norm_num)
      (Real.rpow_pos_of_pos (by norm_num) _)), ?_⟩
  intro n hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let k := lowSmoothnessGrid d C.smoothness n
  let η := lowSmoothnessAmplitude d C.smoothness G.b n
  let x := ↑n
  have hg :
      0 ≤ lowSmoothnessAmplitude d C.smoothness G.b x ∧
        ((2 : ℝ) ^ d + 2) * lowSmoothnessAmplitude d C.smoothness G.b x ≤ G.ternary.ρ ∧
        (lowSmoothnessAmplitude d C.smoothness G.b x) ^ 2 ≤ G.ternary.ρ := by
    have hn := lowSmoothnessAmplitude_nonneg (d := d) C.smoothness_pos G.b_pos.le hnR
    have hbnd := lowSmoothnessAmplitude_le_budget (d := d) C.smoothness_pos G.b_pos.le hnR
    refine ⟨hn, ?_, (pow_le_pow_left₀ hn hbnd 2).trans G.variance_guard⟩
    exact (mul_le_mul_of_nonneg_left hbnd (by positivity : 0 ≤ (2 : ℝ) ^ d + 2)).trans G.field_guard
  have hbudget : gridUniformScoreBudget G.ternary k n η ≤ 1 := by
    let x := ↑n
    let Q := lowSmoothnessScoreConstant G.ternary
    have he : gridUniformScoreBudget G.ternary k n η =
        lowSmoothnessScoreConstant G.ternary *
          ((n : ℝ) ^ 2 * (lowSmoothnessAmplitude d C.smoothness G.b n) ^ 4 /
            (lowSmoothnessGrid d C.smoothness n : ℝ) ^ d) := by
      dsimp [gridUniformScoreBudget, lowSmoothnessScoreConstant, k, η]
      ring
    rw [he]
    exact (mul_le_mul_of_nonneg_left (lowSmoothness_numeric_score_budget C.smoothness_pos G.b_pos.le hnR)
      (lowSmoothnessScoreConstant_nonneg G.ternary)).trans G.score_guard
  have hprior : ENNReal.ofReal (η ^ 2 / 3) ≤ minimaxRMS C n := by
    have hnonneg : 0 ≤ η ^ 2 / 3 := by positivity
    have hlower : ENNReal.ofReal (η ^ 2 / 3) ^ 2 ≤ minimaxRisk C n := by
      rw [minimaxRisk_eq_inf_bounded]
      apply le_iInf
      intro T
      rw [← ENNReal.ofReal_pow hnonneg 2]
      apply (ENNReal.ofReal_le_iff_le_toReal (boundedEstimator_worstCaseRisk_ne_top C T)).mpr
      have hsep := grid_prior_boundedEstimator_separation C G.ternary k η G.b (by
          have hk4 := lowSmoothnessGrid_ge_four (d := d) C.smoothness_pos hnR
          omega) hs1 G.b_pos.le hg.1
        hg.2.1 hg.2.2 (rfl) G.holder_guard (lowSmoothness_design_occupancy C.smoothness_pos hd hnR) hbudget T
      have hdiv : η ^ 2 / 3 ≤ Real.sqrt ((worstCaseRisk C T.val).toReal) := by linarith
      have hsq := pow_le_pow_left₀ hnonneg hdiv 2
      rwa [Real.sq_sqrt ENNReal.toReal_nonneg] at hsq
    have h := ENNReal.rpow_le_rpow hlower (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have he : (ENNReal.ofReal (η ^ 2 / 3) ^ 2) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (η ^ 2 / 3) := by
      rw [← ENNReal.rpow_natCast_mul]
      norm_num
    rw [he] at h
    exact h
  have hseparation := lowSmoothness_variance_separation (d := d) (b := G.b)
    C.smoothness_pos hnR
  apply (ENNReal.ofReal_le_ofReal ?_).trans hprior
  refine Eq.trans_le ?_ (div_le_div_of_nonneg_right hseparation (by norm_num))
  ring
end

section
/-! The complete all-sample-size low-smoothness minimax bracket from the
constructed pair estimator and the actual ternary submodels. -/

set_option backward.isDefEq.respectTransparency false

variable {d n : ℕ} {C : ModelConstants d}

/-- A genuine lower bound for the maximum of the two low-smoothness rates,
including the critical dimension and n = 1. -/
theorem low_smoothness_max_minimax_lower (hs : C.smoothness ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (c * lowSmoothnessScale C.smoothness d n) ≤ minimaxRMS C n := by
  by_cases hd : (d : ℝ) ≤ 4 * C.smoothness
  · obtain ⟨c, hc, hbound⟩ := parametric_minimax_lower C
    refine ⟨c, hc, ?_⟩
    intro n hn
    have lowSmoothnessScale_eq_root :
        lowSmoothnessScale C.smoothness d n = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hexp : -(4 * C.smoothness / ((d : ℝ) + 4 * C.smoothness)) ≤
          -(1 / 2 : ℝ) := by
        apply neg_le_neg
        apply (le_div_iff₀ (by
            linarith [C.smoothness_pos])).mpr
        nlinarith
      exact max_eq_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1 : ℝ) ≤ n) hexp)
    rw [lowSmoothnessScale_eq_root]
    exact hbound n hn
  · obtain ⟨c, hc, hbound⟩ := low_smoothness_nonparametric_minimax_lower hs (le_of_not_ge hd)
    refine ⟨c, hc, ?_⟩
    intro n hn
    have lowSmoothnessScale_eq_nonparametric :
        lowSmoothnessScale C.smoothness d n =
          (n : ℝ) ^ (-4 * C.smoothness / ((d : ℝ) + 4 * C.smoothness)) := by
      have hexp : -(1 / 2 : ℝ) ≤ -(4 * C.smoothness / ((d : ℝ) + 4 * C.smoothness)) := by
        apply neg_le_neg
        apply (div_le_iff₀ (by
            linarith [C.smoothness_pos])).mpr
        nlinarith
      have he : -(4 * C.smoothness / ((d : ℝ) + 4 * C.smoothness)) =
          -4 * C.smoothness / ((d : ℝ) + 4 * C.smoothness) := by ring
      simpa only [lowSmoothnessScale, he] using max_eq_right
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1 : ℝ) ≤ n) hexp)
    rw [lowSmoothnessScale_eq_nonparametric]
    exact hbound n hn

/-- Manuscript `thm:main2`: both bounds hold for the original statistical
class, with one positive constant for every sample size n ≥ 1. -/
theorem paper_low_smoothness : LowSmoothnessClaim C := by
  intro hs
  obtain ⟨c, hc, hbound⟩ := low_smoothness_max_minimax_lower hs
  let A := max (elementaryRMSConstant C) (max 1 c⁻¹)
  have hA : 0 < A := lt_of_lt_of_le (by norm_num) ((le_max_left 1 c⁻¹).trans (le_max_right _ _))
  have hAcinv : c⁻¹ ≤ A := (le_max_right 1 c⁻¹).trans (le_max_right _ _)
  have hAc : A⁻¹ ≤ c := by
    apply LE.le.trans_eq ((inv_le_inv₀ hA (inv_pos.mpr hc)).mpr hAcinv)
    exact inv_inv c
  refine ⟨A, hA, ?_⟩
  intro n hn
  have hscale : 0 ≤ lowSmoothnessScale C.smoothness d n := (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans (le_max_left _ _)
  constructor
  · exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAc hscale)).trans (hbound n hn)
  · have hupper := (ENNReal.rpow_le_rpow
        (minimaxRisk_le_worstCaseRisk C (elementaryEstimator C n))
        (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
      (by
        simpa only [elementarySmoothness, min_eq_left hs] using elementary_rms_upper C (by omega : 0 < n))
    have he : -4 * C.smoothness / ((d : ℝ) + 4 * C.smoothness) =
        -(4 * C.smoothness / ((d : ℝ) + 4 * C.smoothness)) := by ring
    change minimaxRMS C n ≤ _ at hupper
    have hu : minimaxRMS C n ≤ ENNReal.ofReal
        (elementaryRMSConstant C * lowSmoothnessScale C.smoothness d n) := by
      simpa only [he, lowSmoothnessScale] using hupper
    exact hu.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hscale))
end

end NearlyMinimax
