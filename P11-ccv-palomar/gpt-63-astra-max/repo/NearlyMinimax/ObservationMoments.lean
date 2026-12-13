module

public import NearlyMinimax.Projection
public import NearlyMinimax.Ternary

@[expose] public section

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NearlyMinimax

/-! Actual finite-product conditional sampling laws for the original model. -/

/-- The indexed product of Markov kernels, evaluated coordinate by coordinate. -/
def finiteProductKernel {ι α β : Type*} [Fintype ι]
    [MeasurableSpace α] [MeasurableSpace β]
    (κ : ι → Kernel α β) [∀ i, IsMarkovKernel (κ i)] :
    Kernel (ι → α) (ι → β) where
  toFun x := Measure.pi (fun i => κ i (x i))
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter
        generateFrom_pi.symm isPiSystem_pi with
    | empty => simp only [measure_empty]; exact measurable_const
    | basic s hs =>
        obtain ⟨t, ht, rfl⟩ := hs
        simp_rw [Measure.pi_pi]
        exact Finset.measurable_prod Finset.univ
          (fun i _ => (Kernel.measurable_coe (κ i) (ht i (mem_univ i))).comp
            (measurable_pi_apply i))
    | compl s hs ih =>
        simp_rw [measure_compl hs (measure_ne_top _ _), measure_univ]
        exact measurable_const.sub ih
    | iUnion f hd hf ih =>
        simp_rw [measure_iUnion hd hf]
        exact Measurable.tsum ih
    | x_4 => infer_instance

instance finiteProductKernel_markov {ι α β : Type*} [Fintype ι]
    [MeasurableSpace α] [MeasurableSpace β]
    (κ : ι → Kernel α β) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (finiteProductKernel κ) :=
  ⟨fun x => inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i => κ i (x i))))⟩

theorem finiteProductKernel_apply {ι α β : Type*} [Fintype ι]
    [MeasurableSpace α] [MeasurableSpace β]
    (κ : ι → Kernel α β) [∀ i, IsMarkovKernel (κ i)] (x : ι → α) :
    finiteProductKernel κ x = Measure.pi (fun i => κ i (x i)) := rfl

section
variable {ι α β : Type*}

/-- Reassemble separate design and error vectors into coordinate pairs. -/
def pairVectors (z : (ι → α) × (ι → β)) : ι → α × β :=
  fun i => (z.1 i, z.2 i)

theorem pairVectors_measurable [MeasurableSpace α] [MeasurableSpace β] :
    Measurable (pairVectors (ι := ι) (α := α) (β := β)) :=
  Measurable.of_eval (fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

end

section
variable {d : ℕ} (θ : RegressionParameter d) (n : ℕ) {ι α β : Type*} [Fintype ι]
  [MeasurableSpace α] [MeasurableSpace β] {μ : ι → Measure α}
  [∀ i, IsProbabilityMeasure (μ i)]

/-- Tonelli factorization for coordinate functions under a product probability law. -/
theorem lintegral_coordinate_product
    {f : ι → α → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ a, f i a ∂μ i := by
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun (i : ι) (x : ι → α) => f i (x i))
    (iIndepFun_pi (μ := μ) (X := f) (fun i => (hf i).aemeasurable))
    (fun i => (hf i).comp (measurable_pi_apply i))]
  apply Finset.prod_congr rfl
  intro i _
  exact lintegral_map' (hf i).aemeasurable (measurable_pi_apply i).aemeasurable |>.symm.trans
    (by rw [(measurePreserving_eval μ i).map_eq])

def designVectorLaw :
    Measure (Fin n → Covariate d) := Measure.pi (fun _ => designLaw θ)

def conditionalErrorLaw {n : ℕ} (θ : RegressionParameter d)
    (x : Fin n → Covariate d) : Measure (Fin n → ℝ) :=
  Measure.pi (fun i => θ.errors (x i))

def conditionalErrorKernel :
    Kernel (Fin n → Covariate d) (Fin n → ℝ) :=
  finiteProductKernel (fun _ => θ.errors)

end

instance conditionalErrorKernel_markov {d : ℕ} (θ : RegressionParameter d) (n : ℕ) :
    IsMarkovKernel (conditionalErrorKernel θ n) := by
  unfold conditionalErrorKernel
  infer_instance

instance conditionalErrorLaw_probability {d n : ℕ} (θ : RegressionParameter d)
    (x : Fin n → Covariate d) : IsProbabilityMeasure (conditionalErrorLaw θ x) := by
  unfold conditionalErrorLaw
  infer_instance

section
variable {d : ℕ} {C : ModelConstants d} {n : ℕ} (θ : RegressionParameter d)

/-- Reconstruct observations from the design and error vectors. -/
def samplesFromDesignErrors
    (z : (Fin n → Covariate d) × (Fin n → ℝ)) : Fin n → Observation d :=
  fun i => (z.1 i, θ.regression (z.1 i) + z.2 i)

variable {θ}

theorem samplesFromDesignErrors_measurable
    (hf : Measurable θ.regression) : Measurable (samplesFromDesignErrors (n := n) θ) :=
  Measurable.of_eval (fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((hf.comp ((measurable_pi_apply i).comp measurable_fst)).add
        ((measurable_pi_apply i).comp measurable_snd)))

/-- An equality of the actual original sample measure, not an assumed conditional law. -/
theorem sampleLaw_eq_conditional_map
    (hθ : Admissible C θ) (n : ℕ) :
    sampleLaw θ n =
      ((designVectorLaw θ n).compProd (conditionalErrorKernel θ n)).map
        (samplesFromDesignErrors θ) := by
  let := designLaw_isProbability C θ hθ
  have hm : Measurable (fun z : Covariate d × ℝ =>
      (z.1, θ.regression z.1 + z.2)) :=
    measurable_fst.prodMk ((hθ.2.1.comp measurable_fst).add measurable_snd)
  let μ : Fin n → Measure (Covariate d) := fun _ => designLaw θ
  let κ : Fin n → Kernel (Covariate d) ℝ := fun _ => θ.errors
  have hp :
      Measure.pi (fun i => (μ i).compProd (κ i)) =
        ((Measure.pi μ).compProd (finiteProductKernel κ)).map pairVectors := by
    apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply pairVectors_measurable (MeasurableSet.univ_pi hs),
      Measure.compProd_apply (pairVectors_measurable (MeasurableSet.univ_pi hs))]
    have hsection (x : Fin n → (Covariate d)) :
        Prod.mk x ⁻¹' (pairVectors ⁻¹' Set.univ.pi s) =
          Set.univ.pi (fun i => Prod.mk (x i) ⁻¹' s i) := rfl
    simp_rw [hsection, finiteProductKernel_apply, Measure.pi_pi]
    rw [lintegral_coordinate_product
      (fun i => Kernel.measurable_kernel_prodMk_left (hs i))]
    simp_rw [Measure.compProd_apply (hs _)]
  have hv : Measurable (fun z : Fin n → Covariate d × ℝ =>
      fun i => ((z i).1, θ.regression (z i).1 + (z i).2)) :=
    Measurable.of_eval (fun i => hm.comp (measurable_pi_apply i))
  unfold sampleLaw observationLaw
  rw [← Measure.pi_map_pi (fun _ => hm.aemeasurable), hp, Measure.map_map hv pairVectors_measurable]
  rfl

end

section
variable {d n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : ModelConstants d} {T : Estimator d n} (θ : RegressionParameter d)
  (hθ : Admissible C θ)
include hθ

/-- The paper's extended-valued mean square risk is exactly the conditional loss average. -/
theorem meanSquaredRisk_conditioning :
    meanSquaredRisk T θ =
      ∫⁻ x, ∫⁻ u, ENNReal.ofReal
        ((T.val (samplesFromDesignErrors θ (x, u)) - θ.variance) ^ 2)
        ∂conditionalErrorLaw θ x ∂designVectorLaw θ n := by
  have sampleLaw_lintegral_conditioning (g : (Fin n → Observation d) → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ z, g z ∂sampleLaw θ n) =
        ∫⁻ x, ∫⁻ u, g (samplesFromDesignErrors θ (x, u))
          ∂conditionalErrorLaw θ x ∂designVectorLaw θ n := by
    let := designLaw_isProbability C θ hθ
    let : IsProbabilityMeasure (designVectorLaw θ n) :=
      inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => designLaw θ)))
    have hgm : Measurable (fun z : (Fin n → Covariate d) × (Fin n → ℝ) =>
        g (samplesFromDesignErrors θ z)) :=
      hg.comp (samplesFromDesignErrors_measurable hθ.2.1)
    rw [sampleLaw_eq_conditional_map hθ,
      lintegral_map' hg.aemeasurable (samplesFromDesignErrors_measurable hθ.2.1).aemeasurable,
      Measure.lintegral_compProd hgm]
    rfl
  apply sampleLaw_lintegral_conditioning
  measurability

/-- Bochner Fubini for every integrable vector-valued observation function. -/
theorem sampleLaw_integral_conditioning
    {g : (Fin n → Observation d) → E} (hg : Integrable g (sampleLaw θ n)) :
    (∫ z, g z ∂sampleLaw θ n) =
      ∫ x, ∫ u, g (samplesFromDesignErrors θ (x, u))
        ∂conditionalErrorLaw θ x ∂designVectorLaw θ n := by
  let := designLaw_isProbability C θ hθ
  let : IsProbabilityMeasure (designVectorLaw θ n) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => designLaw θ)))
  have hm := samplesFromDesignErrors_measurable (n := n) hθ.2.1
  have hmap : Integrable g
      (((designVectorLaw θ n).compProd (conditionalErrorKernel θ n)).map
        (samplesFromDesignErrors θ)) := by
    rwa [← sampleLaw_eq_conditional_map hθ]
  rw [sampleLaw_eq_conditional_map hθ,
    integral_map hm.aemeasurable hmap.aestronglyMeasurable,
    Measure.integral_compProd (by
      simpa only [Function.comp_def] using hmap.comp_measurable hm)]
  rfl

omit hθ

theorem conditionalErrorLaw_integral_coordinate
    {x : Fin n → Covariate d} {i : Fin n} (g : ℝ → ℝ) (hg : Measurable g) :
    (∫ u, g (u i) ∂conditionalErrorLaw θ x) = ∫ a, g a ∂θ.errors (x i) := by
  have h := integral_map (μ := Measure.pi (fun j => θ.errors (x j)))
    (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable
  rw [(measurePreserving_eval (fun j => θ.errors (x j)) i).map_eq] at h
  exact h.symm

/-- The design law is supported on the actual cube, even before admissibility. -/
theorem designLaw_cube_ae :
    ∀ᵐ x ∂designLaw θ, x ∈ unitCube d := by
  exact (ae_restrict_mem (by
      have heq : unitCube d = Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1) := by
        ext x
        simp only [unitCube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
          true_imp_iff, Set.mem_Icc]
      measurability)).filter_mono (withDensity_absolutelyContinuous (cubeVolume d)
    (fun x => ENNReal.ofReal (θ.density x))).ae_le

include hθ

/-- All fixed-design hypotheses used by projection risk bounds follow from
admissibility for almost every vector of iid design points. -/
theorem admissible_conditional_error_facts
    (n : ℕ) :
    ∀ᵐ x ∂designVectorLaw θ n,
      (∀ i, x i ∈ unitCube d) ∧
      (∀ i, MemLp (fun u : Fin n → ℝ => u i) 4 (conditionalErrorLaw θ x)) ∧
      iIndepFun (fun i (u : Fin n → ℝ) => u i) (conditionalErrorLaw θ x) ∧
      (∀ i, (∫ u, u i ∂conditionalErrorLaw θ x) = 0) ∧
      (∀ i, (∫ u, (u i) ^ 2 ∂conditionalErrorLaw θ x) = θ.variance) ∧
      (∀ i, (∫ u, (u i) ^ 4 ∂conditionalErrorLaw θ x) ≤ C.fourthBound) := by
  let := designLaw_isProbability C θ hθ
  have hgood : ∀ᵐ x ∂designVectorLaw θ n, ∀ i,
      x i ∈ unitCube d ∧
      Integrable (fun u : ℝ => u) (θ.errors (x i)) ∧
      Integrable (fun u : ℝ => u ^ 2) (θ.errors (x i)) ∧
      Integrable (fun u : ℝ => u ^ 4) (θ.errors (x i)) ∧
      (∫ u : ℝ, u ∂θ.errors (x i)) = 0 ∧
      (∫ u : ℝ, u ^ 2 ∂θ.errors (x i)) = θ.variance ∧
      (∫ u : ℝ, u ^ 4 ∂θ.errors (x i)) ≤ C.fourthBound := by
    apply eventually_all.mpr
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => designLaw θ) (i := i)).eventually
      ((designLaw_cube_ae θ).and hθ.2.2.2.2.2.2.2)
  filter_upwards [hgood] with x hx
  refine ⟨fun i => (hx i).1, ?_, iIndepFun_pi (μ := fun i => θ.errors (x i)) (X := fun _ => id)
    (fun _ => aemeasurable_id), ?_, ?_, ?_⟩
  · intro i
    have h4 := (hx i).2.2.2.1
    have memLp_id_four_of_integrable_fourth : MemLp (fun u : ℝ => u) 4 (θ.errors (x i)) := by
      apply (integrable_norm_rpow_iff (f := fun u : ℝ => u) (p := 4)
        aestronglyMeasurable_id (by norm_num) (by simp)).mp
      have heq : (fun u : ℝ => ‖u‖ ^ ((4 : ℝ≥0∞).toReal)) = (fun u => u ^ 4) := by
        funext u
        norm_num only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
        apply Eq.trans (Real.rpow_natCast _ _)
        apply Eq.trans (abs_pow u 4).symm
        exact abs_of_nonneg (by positivity)
      grind
    simpa only [Function.comp_def, Function.eval, conditionalErrorLaw] using
      memLp_id_four_of_integrable_fourth.comp_measurePreserving
        (measurePreserving_eval (fun j => θ.errors (x j)) i)
  · intro i
    rw [conditionalErrorLaw_integral_coordinate θ (fun u => u) measurable_id]
    simp [*]
  · intro i
    rw [conditionalErrorLaw_integral_coordinate θ (fun u => u ^ 2) (by fun_prop)]
    simp [*]
  · intro i
    rw [conditionalErrorLaw_integral_coordinate θ (fun u => u ^ 4) (by fun_prop)]
    simp [*]

end

section
/-! Response moments under the original covariate-dependent error model.
All localization bounds are derived from the actual observation measure. -/

set_option backward.isDefEq.respectTransparency false

section
variable {d : ℕ} (C : ModelConstants d)

def responseSecondBound : ℝ :=
  C.holderBound ^ 2 + C.varianceUpper

def responseFourthBound : ℝ :=
  8 * (C.holderBound ^ 4 + C.fourthBound)

end

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {f H B : ℝ} (_hH : 0 ≤ H) (hf : |f| ≤ H)
  (h4 : Integrable (fun u : ℝ => u ^ 4) μ) {d : ℕ} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] (C : ModelConstants d) {θ : RegressionParameter d}
  (hθ : Admissible C θ) {A : Set (Covariate d)} (hA : MeasurableSet A)
  (w : Covariate d → ℝ≥0∞) (hw : Measurable w)

theorem responseSecondBound_pos :
    0 < responseSecondBound C := by
  have hv := C.varianceLower_pos.trans C.variance_interval
  unfold responseSecondBound
  positivity

theorem responseFourthBound_pos :
    0 < responseFourthBound C := by
  have h4 := lt_of_le_of_lt (sq_nonneg _) C.fourth_margin
  unfold responseFourthBound
  positivity

include hθ

variable {C}

/-- Single-observation Tonelli disintegration for the model's actual law. -/
theorem observationLaw_lintegral_conditioning
    (g : Observation d → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z, g z ∂observationLaw θ) =
      ∫⁻ x, ∫⁻ u, g (x, θ.regression x + u) ∂θ.errors x ∂designLaw θ := by
  let := designLaw_isProbability C θ hθ
  have hm : Measurable (fun z : Covariate d × ℝ =>
      (z.1, θ.regression z.1 + z.2)) :=
    measurable_fst.prodMk ((hθ.2.1.comp measurable_fst).add measurable_snd)
  unfold observationLaw
  rw [lintegral_map' hg.aemeasurable hm.aemeasurable]
  simpa only [Function.comp_def] using Measure.lintegral_compProd (hg.comp hm)

/-- Single-observation Bochner disintegration, with integrability explicit. -/
theorem observationLaw_integral_conditioning
    {g : Observation d → E} (hg : Integrable g (observationLaw θ)) :
    (∫ z, g z ∂observationLaw θ) =
      ∫ x, ∫ u, g (x, θ.regression x + u) ∂θ.errors x ∂designLaw θ := by
  let := designLaw_isProbability C θ hθ
  have hm : Measurable (fun z : Covariate d × ℝ =>
      (z.1, θ.regression z.1 + z.2)) :=
    measurable_fst.prodMk ((hθ.2.1.comp measurable_fst).add measurable_snd)
  unfold observationLaw at hg ⊢
  rw [integral_map hm.aemeasurable hg.aestronglyMeasurable]
  simpa only [Function.comp_def] using Measure.integral_compProd (hg.comp_measurable hm)

omit hθ
include h4

/-- A shift of an unbounded fourth-integrable error is fourth integrable. -/
theorem integrable_shift_fourth :
    Integrable (fun u => (f + u) ^ 4) μ := by
  apply (((integrable_const (f ^ 4)).add h4).const_mul 8).mono' ((measurable_const.add measurable_id).pow_const 4).aestronglyMeasurable
  filter_upwards [] with u
  change ‖(f + u) ^ 4‖ ≤ 8 * (f ^ 4 + u ^ 4)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (f + u) ^ 4)]
  have hp := (show Even (4 : ℕ) by decide).add_pow_le (a := f) (b := u)
  norm_num at hp
  order

include _hH hf

theorem integral_shift_fourth_le
    (hB : (∫ u : ℝ, u ^ 4 ∂μ) ≤ B) :
    (∫ u : ℝ, (f + u) ^ 4 ∂μ) ≤ 8 * (H ^ 4 + B) := by
  have hmono : (∫ u : ℝ, (f + u) ^ 4 ∂μ) ≤
      ∫ u : ℝ, 8 * (f ^ 4 + u ^ 4) ∂μ := by
    apply integral_mono (integrable_shift_fourth h4)
      (((integrable_const (f ^ 4)).add h4).const_mul 8)
    intro u
    have hp := (show Even (4 : ℕ) by decide).add_pow_le (a := f) (b := u)
    norm_num at hp
    exact hp
  have hf4 : f ^ 4 ≤ H ^ 4 := by
    refine Eq.trans_le ?_ (pow_le_pow_left₀ (abs_nonneg f) hf 4)
    grind
  rw [integral_const_mul, integral_add (integrable_const _) h4, integral_const] at hmono
  simp at hmono
  nlinarith

omit _hH hf h4
include hθ

theorem admissible_conditional_response_second :
    ∀ᵐ x ∂designLaw θ,
      Integrable (fun u : ℝ => (θ.regression x + u) ^ 2) (θ.errors x) ∧
      (∫ u : ℝ, (θ.regression x + u) ^ 2 ∂θ.errors x) =
        θ.regression x ^ 2 + θ.variance ∧
      (∫ u : ℝ, (θ.regression x + u) ^ 2 ∂θ.errors x) ≤ responseSecondBound C := by
  filter_upwards [designLaw_cube_ae θ, hθ.2.2.2.2.2.2.2] with x hx hm
  have h2 : MemLp (fun u : ℝ => u) 2 (θ.errors x) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hm.2.1
  have heq := response_second_moment_of_centered_error h2 hm.2.2.2.1 hm.2.2.2.2.1
    (θ.regression x)
  refine ⟨((memLp_const (θ.regression x)).add h2).integrable_sq, heq, ?_⟩
  rw [heq]
  have hf := admissible_regression_value_bound hθ hx
  have hfsq : θ.regression x ^ 2 ≤ C.holderBound ^ 2 := by
    refine Eq.trans_le ?_ (pow_le_pow_left₀ (abs_nonneg _) hf 2)
    rw [sq_abs]
  exact add_le_add hfsq hθ.2.2.2.2.2.2.1

include hw

/-- Arbitrary nonnegative design weights may localize the response fourth moment. -/
theorem observationLaw_weighted_fourth_le :
    (∫⁻ z, w z.1 * ENNReal.ofReal (z.2 ^ 4) ∂observationLaw θ) ≤
      ENNReal.ofReal (responseFourthBound C) * ∫⁻ x, w x ∂designLaw θ := by
  rw [observationLaw_lintegral_conditioning hθ
    (fun z => w z.1 * ENNReal.ofReal (z.2 ^ 4))
    ((hw.comp measurable_fst).mul
      (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const 4)))]
  trans ∫⁻ x, w x * ENNReal.ofReal (responseFourthBound C) ∂designLaw θ
  · apply lintegral_mono_ae
    filter_upwards [(show ∀ᵐ x ∂designLaw θ,
        Integrable (fun u : ℝ => (θ.regression x + u) ^ 4) (θ.errors x) ∧
        (∫ u : ℝ, (θ.regression x + u) ^ 4 ∂θ.errors x) ≤ responseFourthBound C by
        filter_upwards [designLaw_cube_ae θ, hθ.2.2.2.2.2.2.2] with x hx hm
        exact ⟨integrable_shift_fourth hm.2.2.1,
          integral_shift_fourth_le C.holderBound_pos.le
            (admissible_regression_value_bound hθ hx) hm.2.2.1 hm.2.2.2.2.2⟩)] with x hx
    rw [lintegral_const_mul (w x)
      (f := fun u : ℝ => ENNReal.ofReal ((θ.regression x + u) ^ 4)) (by fun_prop)]
    gcongr
    rw [← ofReal_integral_eq_lintegral_ofReal hx.1
      (Eventually.of_forall (fun u => by positivity))]
    bound
  rw [lintegral_mul_const _ hw, mul_comm]

theorem observationLaw_weighted_second_le :
    (∫⁻ z, w z.1 * ENNReal.ofReal (z.2 ^ 2) ∂observationLaw θ) ≤
      ENNReal.ofReal (responseSecondBound C) * ∫⁻ x, w x ∂designLaw θ := by
  rw [observationLaw_lintegral_conditioning hθ
    (fun z => w z.1 * ENNReal.ofReal (z.2 ^ 2))
    ((hw.comp measurable_fst).mul
      (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const 2)))]
  trans ∫⁻ x, w x * ENNReal.ofReal (responseSecondBound C) ∂designLaw θ
  · apply lintegral_mono_ae
    filter_upwards [admissible_conditional_response_second hθ] with x hx
    rw [lintegral_const_mul (w x)
      (f := fun u : ℝ => ENNReal.ofReal ((θ.regression x + u) ^ 2)) (by fun_prop)]
    gcongr
    rw [← ofReal_integral_eq_lintegral_ofReal hx.1
      (Eventually.of_forall (fun u => by positivity))]
    bound
  rw [lintegral_mul_const _ hw, mul_comm]

omit hw

/-- The observed covariate has exactly the original design marginal. -/
theorem observationLaw_fst_measurePreserving :
    MeasurePreserving (Prod.fst : Observation d → Covariate d)
      (observationLaw θ) (designLaw θ) := by
  let := designLaw_isProbability C θ hθ
  refine ⟨measurable_fst, ?_⟩
  have hm : Measurable (fun z : Covariate d × ℝ =>
      (z.1, θ.regression z.1 + z.2)) :=
    measurable_fst.prodMk ((hθ.2.1.comp measurable_fst).add measurable_snd)
  unfold observationLaw
  rw [Measure.map_map measurable_fst hm]
  exact Measure.fst_compProd (designLaw θ) θ.errors

theorem observationLaw_response_fourth_integrable :
    Integrable (fun z : Observation d => z.2 ^ 4) (observationLaw θ) := by
  refine ⟨(measurable_snd.pow_const 4).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have heq : (fun z : Observation d => ‖z.2 ^ 4‖ₑ) =
      (fun z => ENNReal.ofReal (z.2 ^ 4)) := by
    funext z
    exact Real.enorm_of_nonneg (by positivity)
  rw [heq]
  exact lt_of_le_of_lt (by
      let := designLaw_isProbability C θ hθ
      simpa using observationLaw_weighted_fourth_le hθ (fun _ => 1) measurable_const) ENNReal.ofReal_lt_top

theorem observationLaw_response_memLp_two :
    MemLp (Prod.snd : Observation d → ℝ) 2 (observationLaw θ) := by
  let := observationLaw_isProbability C θ hθ
  have observationLaw_response_memLp_four :
      MemLp (Prod.snd : Observation d → ℝ) 4 (observationLaw θ) := by
    apply (integrable_norm_rpow_iff (f := Prod.snd) (p := 4)
      measurable_snd.aestronglyMeasurable (by norm_num) (by simp)).mp
    have heq : (fun z : Observation d => ‖z.2‖ ^ ((4 : ℝ≥0∞).toReal)) =
        (fun z => z.2 ^ 4) := by
      funext z
      norm_num only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
      apply Eq.trans (Real.rpow_natCast _ _)
      apply Eq.trans (abs_pow z.2 4).symm
      exact abs_of_nonneg (by positivity)
    rw [heq]
    exact observationLaw_response_fourth_integrable hθ
  exact observationLaw_response_memLp_four.mono_exponent (by norm_num)

include hA

theorem observationLaw_localized_second_integral_le :
    (∫ z, (Prod.fst ⁻¹' A).indicator (fun z : Observation d => z.2 ^ 2) z
      ∂observationLaw θ) ≤ responseSecondBound C * (designLaw θ).real A := by
  have hh :
      (∫⁻ z, ENNReal.ofReal
        ((Prod.fst ⁻¹' A).indicator (fun z : Observation d => z.2 ^ 2) z)
        ∂observationLaw θ) ≤ ENNReal.ofReal (responseSecondBound C) * designLaw θ A := by
    have hh := observationLaw_weighted_second_le hθ
      (A.indicator (fun _ => 1)) (measurable_const.indicator hA)
    have heq : (fun z : Observation d => A.indicator (fun _ => (1 : ℝ≥0∞)) z.1 *
        ENNReal.ofReal (z.2 ^ 2)) = (fun z => ENNReal.ofReal
        ((Prod.fst ⁻¹' A).indicator (fun z : Observation d => z.2 ^ 2) z)) := by
      funext z
      by_cases hz : z.1 ∈ A <;> simp [hz]
    rw [heq, lintegral_indicator_const hA, one_mul] at hh
    order
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((observationLaw_response_memLp_two hθ).integrable_sq.indicator
      (measurable_fst hA))
    (Eventually.of_forall (fun z => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _))] at hh
  have hb := responseSecondBound_pos C
  let := designLaw_isProbability C θ hθ
  have heq : ENNReal.ofReal (responseSecondBound C) * designLaw θ A =
      ENNReal.ofReal (responseSecondBound C * (designLaw θ).real A) := by
    rw [ENNReal.ofReal_mul hb.le, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (designLaw θ) A)]
  rw [heq] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh

theorem observationLaw_localized_fourth_integral_le :
    (∫ z, (Prod.fst ⁻¹' A).indicator (fun z : Observation d => z.2 ^ 4) z
      ∂observationLaw θ) ≤ responseFourthBound C * (designLaw θ).real A := by
  have hh :
      (∫⁻ z, ENNReal.ofReal
        ((Prod.fst ⁻¹' A).indicator (fun z : Observation d => z.2 ^ 4) z)
        ∂observationLaw θ) ≤ ENNReal.ofReal (responseFourthBound C) * designLaw θ A := by
    have hh := observationLaw_weighted_fourth_le hθ
      (A.indicator (fun _ => 1)) (measurable_const.indicator hA)
    have heq : (fun z : Observation d => A.indicator (fun _ => (1 : ℝ≥0∞)) z.1 *
        ENNReal.ofReal (z.2 ^ 4)) = (fun z => ENNReal.ofReal
        ((Prod.fst ⁻¹' A).indicator (fun z : Observation d => z.2 ^ 4) z)) := by
      funext z
      by_cases hz : z.1 ∈ A <;> simp [hz]
    rw [heq, lintegral_indicator_const hA, one_mul] at hh
    order
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((observationLaw_response_fourth_integrable hθ).indicator
      (measurable_fst hA))
    (Eventually.of_forall (fun z => Set.indicator_nonneg (fun _ _ => by positivity) _))] at hh
  have hb := responseFourthBound_pos C
  let := designLaw_isProbability C θ hθ
  have heq : ENNReal.ofReal (responseFourthBound C) * designLaw θ A =
      ENNReal.ofReal (responseFourthBound C * (designLaw θ).real A) := by
    rw [ENNReal.ofReal_mul hb.le, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (designLaw θ) A)]
  rw [heq] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh

theorem observationLaw_localized_response_energy_le :
    (∫ z, (Prod.fst ⁻¹' A).indicator
      (fun z : Observation d => (1 + |z.2|) ^ 2) z ∂observationLaw θ) ≤
      (2 * (1 + responseSecondBound C)) * (designLaw θ).real A := by
  let := observationLaw_isProbability C θ hθ
  have hi : Integrable (fun z : Observation d => (1 + |z.2|) ^ 2)
      (observationLaw θ) := ((memLp_const (1 : ℝ)).add (by
          simpa only [Real.norm_eq_abs] using (observationLaw_response_memLp_two hθ).norm)).integrable_sq
  have hd : Integrable (fun z : Observation d => 2 * (1 + z.2 ^ 2))
      (observationLaw θ) :=
    ((integrable_const (1 : ℝ)).add
      (observationLaw_response_memLp_two hθ).integrable_sq).const_mul 2
  have hb := integral_mono (hi.indicator (measurable_fst hA))
    (hd.indicator (measurable_fst hA)) (fun z => by
      apply Set.indicator_le_indicator
      have hab := sq_nonneg (1 - |z.2|)
      nlinarith [sq_abs z.2])
  have heq : (fun z : Observation d => (Prod.fst ⁻¹' A).indicator
      (fun z => 2 * (1 + z.2 ^ 2)) z) =
      (fun z => 2 * ((Prod.fst ⁻¹' A).indicator (fun _ => (1 : ℝ)) z +
        (Prod.fst ⁻¹' A).indicator (fun z : Observation d => z.2 ^ 2) z)) := by
    funext z
    by_cases hz : z.1 ∈ A <;> simp [hz]
  rw [heq, integral_const_mul,
    integral_add ((integrable_const (1 : ℝ)).indicator (measurable_fst hA))
      ((observationLaw_response_memLp_two hθ).integrable_sq.indicator
        (measurable_fst hA))] at hb
  have hI : (∫ z, (Prod.fst ⁻¹' A).indicator (fun _ : Observation d => (1 : ℝ)) z
      ∂observationLaw θ) = (designLaw θ).real A := by
    rw [integral_indicator_const (1 : ℝ) (measurable_fst hA)]
    simp only [smul_eq_mul, mul_one]
    exact (observationLaw_fst_measurePreserving hθ).measureReal_preimage
      hA.nullMeasurableSet
  rw [hI] at hb
  have hb2 := observationLaw_localized_second_integral_le hθ hA
  nlinarith

/-- Exact localized first moment, with the covariate-dependent conditional law. -/
theorem observationLaw_localized_first_integral :
    (∫ z, (Prod.fst ⁻¹' A).indicator (Prod.snd : Observation d → ℝ) z
      ∂observationLaw θ) =
      ∫ x, A.indicator θ.regression x ∂designLaw θ := by
  let := observationLaw_isProbability C θ hθ
  rw [observationLaw_integral_conditioning hθ
    (((observationLaw_response_memLp_two hθ).integrable (by norm_num)).indicator (measurable_fst hA))]
  apply integral_congr_ae
  filter_upwards [hθ.2.2.2.2.2.2.2] with x hx
  by_cases hxa : x ∈ A
  · simp [hxa, integral_add (integrable_const _) hx.1, hx.2.2.2.1]
  simp [*]

end

section
/-! Two-observation Bochner disintegration on the actual observation law. -/

set_option backward.isDefEq.respectTransparency false

theorem observationPair_integral_conditioning {d : ℕ} {C : ModelConstants d}
    {θ : RegressionParameter d} (hθ : Admissible C θ)
    {g : Observation d × Observation d → ℝ}
    (hg : Integrable g ((observationLaw θ).prod (observationLaw θ))) :
    (∫ z, g z ∂(observationLaw θ).prod (observationLaw θ)) =
      ∫ x : Covariate d × Covariate d,
        ∫ u : ℝ × ℝ, g ((x.1, θ.regression x.1 + u.1),
          (x.2, θ.regression x.2 + u.2)) ∂(θ.errors x.1).prod (θ.errors x.2)
        ∂(designLaw θ).prod (designLaw θ) := by
  let := observationLaw_isProbability C θ hθ
  let := designLaw_isProbability C θ hθ
  have ho := measurePreserving_finTwoArrow (observationLaw θ)
  have hs := sampleLaw_integral_conditioning θ hθ (ho.integrable_comp_of_integrable hg)
  have he : ∀ x : Fin 2 → Covariate d,
      (∫ u, g ((x 0, θ.regression (x 0) + u 0), (x 1, θ.regression (x 1) + u 1))
        ∂conditionalErrorLaw θ x) =
      ∫ u : ℝ × ℝ, g ((x 0, θ.regression (x 0) + u.1),
        (x 1, θ.regression (x 1) + u.2)) ∂(θ.errors (x 0)).prod (θ.errors (x 1)) := by
    intro x
    exact (measurePreserving_piFinTwo (fun i : Fin 2 => θ.errors (x i))).integral_comp'
      (fun u : ℝ × ℝ => g ((x 0, θ.regression (x 0) + u.1),
        (x 1, θ.regression (x 1) + u.2)))
  calc
    _ = ∫ z : Fin 2 → Observation d, g (z 0, z 1) ∂sampleLaw θ 2 :=
      (ho.integral_comp' g).symm
    _ = ∫ x : Fin 2 → Covariate d,
        ∫ u, g ((x 0, θ.regression (x 0) + u 0), (x 1, θ.regression (x 1) + u 1))
          ∂conditionalErrorLaw θ x ∂designVectorLaw θ 2 := hs
    _ = ∫ x : Fin 2 → Covariate d,
        ∫ u : ℝ × ℝ, g ((x 0, θ.regression (x 0) + u.1),
          (x 1, θ.regression (x 1) + u.2)) ∂(θ.errors (x 0)).prod (θ.errors (x 1))
        ∂designVectorLaw θ 2 := by simp_rw [he]
    _ = _ := (measurePreserving_finTwoArrow (designLaw θ)).integral_comp' (fun x : Covariate d × Covariate d =>
      ∫ u : ℝ × ℝ, g ((x.1, θ.regression x.1 + u.1),
        (x.2, θ.regression x.2 + u.2)) ∂(θ.errors x.1).prod (θ.errors x.2))
end

end NearlyMinimax
