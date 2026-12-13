module

public import NearlyMinimax.LowSmoothnessPrior
public import NearlyMinimax.ParametricLower

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace NearlyMinimax

def responseIndexKernel {α : Type*} [MeasurableSpace α] (a V : ℝ) (F : α → ℝ) (hF : Measurable F) :
    Kernel α (Fin 3) where
  toFun x := ∑ y : Fin 3, ENNReal.ofReal (ternaryMass a (F x) V y) • Measure.dirac y
  measurable' := Measure.measurable_of_measurable_coe _ fun _ _ => by
    simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    exact Finset.measurable_sum _ fun y _ => (ENNReal.measurable_ofReal.comp (ternaryMass_measurable_comp a V F hF y)).mul_const _

theorem responseIndexKernel_apply {α : Type*} [MeasurableSpace α] (a V : ℝ)
    (F : α → ℝ) (hF : Measurable F) (x : α) :
    responseIndexKernel a V F hF x = ∑ y : Fin 3, ENNReal.ofReal (ternaryMass a (F x) V y) • Measure.dirac y := rfl

theorem responseIndexKernel_markov {α : Type*} [MeasurableSpace α] (a V : ℝ)
    (F : α → ℝ) (hF : Measurable F) (ha : a ≠ 0) (hp : ∀ x y, 0 ≤ ternaryMass a (F x) V y) :
    IsMarkovKernel (responseIndexKernel a V F hF) :=
  ⟨fun x => ⟨by
    change (∑ y : Fin 3, ENNReal.ofReal (ternaryMass a (F x) V y) • Measure.dirac y) Set.univ = 1
    simp only [Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => hp x y, ternary_normalized a (F x) V ha, ENNReal.ofReal_one]⟩⟩

def responseSampleIndexKernel {α : Type*} [MeasurableSpace α] (n : ℕ) (a V : ℝ)
    (F : α → ℝ) (hF : Measurable F) : Kernel (Fin n → α) (Fin n → Fin 3) where
  toFun x := ∑ y : Fin n → Fin 3, ENNReal.ofReal (∏ i, ternaryMass a (F (x i)) V (y i)) • Measure.dirac y
  measurable' := Measure.measurable_of_measurable_coe _ fun _ _ => by
    simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    exact Finset.measurable_sum _ fun y _ => (ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ =>
      ternaryMass_measurable_comp a V (fun x : Fin n → α => F (x i)) (hF.comp (measurable_pi_apply i)) (y i))).mul_const _

theorem responseSampleIndexKernel_apply {α : Type*} [MeasurableSpace α] (n : ℕ) (a V : ℝ)
    (F : α → ℝ) (hF : Measurable F) (x : Fin n → α) :
    responseSampleIndexKernel n a V F hF x =
      ∑ y : Fin n → Fin 3, ENNReal.ofReal (∏ i, ternaryMass a (F (x i)) V (y i)) • Measure.dirac y := rfl

theorem responseSampleIndexKernel_markov {α : Type*} [MeasurableSpace α] (n : ℕ) (a V : ℝ)
    (F : α → ℝ) (hF : Measurable F) (ha : a ≠ 0) (hp : ∀ x y, 0 ≤ ternaryMass a (F x) V y) :
    IsMarkovKernel (responseSampleIndexKernel n a V F hF) :=
  ⟨fun x => ⟨by
    change (∑ y : Fin n → Fin 3, ENNReal.ofReal (∏ i, ternaryMass a (F (x i)) V (y i)) • Measure.dirac y) Set.univ = 1
    simp only [Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => Finset.prod_nonneg fun i _ => hp (x i) (y i), ← Fintype.prod_sum]
    simp [ternary_normalized a _ V ha]⟩⟩

theorem responseSampleIndexKernel_joint_map {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) (a V : ℝ)
    (F : α → ℝ) (hF : Measurable F) (ha : a ≠ 0) (hp : ∀ x y, 0 ≤ ternaryMass a (F x) V y) :
    ((Measure.pi (fun _ : Fin n => μ)).compProd (responseSampleIndexKernel n a V F hF)).map
      (fun z : (Fin n → α) × (Fin n → Fin 3) => fun i => (z.1 i, z.2 i)) =
      Measure.pi (fun _ : Fin n => μ.compProd (responseIndexKernel a V F hF)) := by
  haveI := responseIndexKernel_markov a V F hF ha hp
  haveI := responseSampleIndexKernel_markov n a V F hF ha hp
  have hm : Measurable (fun z : (Fin n → α) × (Fin n → Fin 3) => fun i => (z.1 i, z.2 i)) := by fun_prop
  symm; refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), Measure.compProd_apply ((MeasurableSet.univ_pi hs).preimage hm)]
  have hinner (x : Fin n → α) :
      responseSampleIndexKernel n a V F hF x
        (Prod.mk x ⁻¹' (fun z : (Fin n → α) × (Fin n → Fin 3) => fun i => (z.1 i, z.2 i)) ⁻¹' Set.pi Set.univ s) =
        ∏ i, ∑ y : Fin 3, ENNReal.ofReal (ternaryMass a (F (x i)) V y) * (s i).indicator 1 (x i, y) := by
    change (∑ y : Fin n → Fin 3, ENNReal.ofReal (∏ i, ternaryMass a (F (x i)) V (y i)) • Measure.dirac y) _ = _
    simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    simp_rw [ENNReal.ofReal_prod_of_nonneg fun i _ => hp (x i) _]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Measure.dirac_apply' _ (((MeasurableSet.univ_pi hs).preimage hm).preimage measurable_prodMk_left)]
    by_cases h : ∀ i, (x i, y i) ∈ s i
    · simp [Set.indicator_of_mem, h, Set.mem_pi]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [Finset.prod_mul_distrib,
        Finset.prod_eq_zero (f := fun j => (s j).indicator 1 (x j, y j)) (Finset.mem_univ i) (Set.indicator_of_notMem hi _),
        mul_zero]
      simp [Set.indicator_of_notMem, Set.mem_pi, h]
  simp_rw [hinner]
  let G : Fin n → α → ℝ≥0∞ := fun i x => ∑ y : Fin 3, ENNReal.ofReal (ternaryMass a (F x) V y) * (s i).indicator 1 (x, y)
  have hG (i : Fin n) : Measurable (G i) := Finset.measurable_sum _ fun y _ =>
    (ENNReal.measurable_ofReal.comp (ternaryMass_measurable_comp a V F hF y)).mul
      ((Measurable.indicator measurable_const (hs i)).comp (measurable_id.prodMk measurable_const))
  change (∫⁻ x, ∏ i, G i (x i) ∂Measure.pi fun _ : Fin n => μ) = _
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ (iIndepFun_pi fun i => (hG i).aemeasurable)
    fun i => (hG i).comp (measurable_pi_apply i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [(measurePreserving_eval (fun _ : Fin n => μ) i).lintegral_comp (hG i), Measure.compProd_apply (hs i)]
  exact lintegral_congr fun x => by
    change ∑ y : Fin 3, ENNReal.ofReal (ternaryMass a (F x) V y) * (s i).indicator 1 (x, y) =
      (∑ y : Fin 3, ENNReal.ofReal (ternaryMass a (F x) V y) • Measure.dirac y) _
    simp only [Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply' _ ((hs i).preimage measurable_prodMk_left),
      smul_eq_mul, Set.indicator, Set.mem_preimage, Pi.one_apply]
    rfl

def encodeDesignResponse {d n : ℕ} (a : ℝ) :
    (Fin n → Covariate d) × (Fin n → Fin 3) → (Fin n → Observation d) :=
  fun z i => (z.1 i, ternaryValue a (z.2 i))

theorem encodeDesignResponse_measurable {d n : ℕ} (a : ℝ) :
    Measurable (encodeDesignResponse (d := d) (n := n) a) :=
  (encodeResponse_measurable a).comp measurable_swap

theorem responseSampleIndexKernel_integral {α : Type*} [MeasurableSpace α]
    (n : ℕ) (a V : ℝ) (F : α → ℝ) (hF : Measurable F) (x : Fin n → α)
    (hp : ∀ i y, 0 ≤ ternaryMass a (F (x i)) V y) (H : (Fin n → Fin 3) → ℝ) :
    (∫ y, H y ∂responseSampleIndexKernel n a V F hF x) =
      ∑ y, (∏ i, ternaryMass a (F (x i)) V (y i)) * H y := by
  change (∫ y, H y ∂∑ y' : Fin n → Fin 3, ENNReal.ofReal (∏ i, ternaryMass a (F (x i)) V (y' i)) • Measure.dirac y') = _
  rw [integral_finsetSum_measure fun y _ => by
    haveI := (Measure.dirac y).smul_finite (c := ENNReal.ofReal (∏ i, ternaryMass a (F (x i)) V (y i))) ENNReal.ofReal_ne_top
    exact Integrable.of_finite]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  exact Finset.sum_congr rfl fun y _ => by rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => hp i (y i))]

theorem uniformTernaryParameter_risk_formula {d n : ℕ}
    (a V : ℝ) (F : Covariate d → ℝ) (hF : Measurable F) (ha : a ≠ 0)
    (hp : ∀ x y, 0 ≤ ternaryMass a (F x) V y) (T : Estimator d n) (B : ℝ) (hB : ∀ z, |T.val z| ≤ B) :
    ENNReal.ofReal (∫ x, ∑ y : Fin n → Fin 3,
      (∏ i, ternaryMass a (F (x i)) V (y i)) * (T.val (encodeDesignResponse a (x, y)) - V) ^ 2
      ∂Measure.pi (fun _ : Fin n => cubeVolume d)) =
      meanSquaredRisk T (uniformTernaryParameter a V F hF ha hp) := by
  haveI := cubeVolume_isProbability d
  haveI := responseIndexKernel_markov a V F hF ha hp
  haveI := responseSampleIndexKernel_markov n a V F hF ha hp
  haveI := ternaryErrorKernel_markov a V F hF ha hp
  have hobs : ((cubeVolume d).compProd (responseIndexKernel a V F hF)).map
      (fun z : Covariate d × Fin 3 => (z.1, ternaryValue a z.2)) =
      observationLaw (uniformTernaryParameter a V F hF ha hp) := by
    have henc : Measurable (fun z : Covariate d × Fin 3 => (z.1, ternaryValue a z.2)) :=
      measurable_fst.prodMk ((measurable_of_countable _).comp measurable_snd)
    have hreal : Measurable (fun z : Covariate d × ℝ => (z.1, F z.1 + z.2)) :=
      measurable_fst.prodMk ((hF.comp measurable_fst).add measurable_snd)
    ext s hs
    rw [Measure.map_apply henc hs, observationLaw]
    change _ = (((designLaw (uniformTernaryParameter a V F hF ha hp)).compProd (ternaryErrorKernel a V F hF)).map
      (fun z : Covariate d × ℝ => (z.1, F z.1 + z.2))) s
    rw [Measure.map_apply hreal hs]
    simp only [designLaw, uniformTernaryParameter, ENNReal.ofReal_one, withDensity_const, one_smul]
    rw [Measure.compProd_apply (hs.preimage henc), Measure.compProd_apply (hs.preimage hreal)]
    refine lintegral_congr fun x => ?_
    change (∑ y : Fin 3, ENNReal.ofReal (ternaryMass a (F x) V y) • Measure.dirac y) _ =
      (∑ y : Fin 3, ENNReal.ofReal (ternaryMass a (F x) V y) • Measure.dirac (ternaryValue a y - F x)) _
    simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun y _ => congrArg _ ?_
    rw [Measure.dirac_apply' _ ((hs.preimage henc).preimage measurable_prodMk_left),
      Measure.dirac_apply' _ ((hs.preimage hreal).preimage measurable_prodMk_left)]
    have he : F x + (ternaryValue a y - F x) = ternaryValue a y := by ring
    by_cases h : (x, ternaryValue a y) ∈ s <;> simp [Set.indicator, he, h]
  have hsingle : MeasurePreserving (fun z : Covariate d × Fin 3 => (z.1, ternaryValue a z.2))
      ((cubeVolume d).compProd (responseIndexKernel a V F hF)) (observationLaw (uniformTernaryParameter a V F hF ha hp)) :=
    ⟨measurable_fst.prodMk ((measurable_of_countable _).comp measurable_snd), hobs⟩
  have : IsProbabilityMeasure (observationLaw (uniformTernaryParameter a V F hF ha hp)) := by rw [← hsingle.map_eq]; infer_instance
  have hmap : ((Measure.pi fun _ : Fin n => cubeVolume d).compProd (responseSampleIndexKernel n a V F hF)).map
      (encodeDesignResponse a) = sampleLaw (uniformTernaryParameter a V F hF ha hp) n := by
    have h := (measurePreserving_pi _ _ fun _ : Fin n => hsingle).map_eq
    rw [← responseSampleIndexKernel_joint_map (cubeVolume d) n a V F hF ha hp] at h
    unfold sampleLaw
    have hmf : Measurable (fun a_1 : Fin n → Covariate d × Fin 3 => fun i => ((a_1 i).1, ternaryValue a (a_1 i).2)) :=
      Measurable.of_eval fun i => (measurable_fst.comp (measurable_pi_apply i)).prodMk
        ((measurable_of_countable _).comp (measurable_snd.comp (measurable_pi_apply i)))
    rw [← h, Measure.map_map hmf (by fun_prop)]
    rfl
  have : IsProbabilityMeasure (sampleLaw (uniformTernaryParameter a V F hF ha hp) n) := by rw [← hmap]; infer_instance
  have hm : Measurable (fun z => (T.val z - V) ^ 2) := (T.property.sub_const V).pow_const 2
  have hbound (z : Fin n → Observation d) : |(T.val z - V) ^ 2| ≤ (B + |V|) ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ((abs_sub (T.val z) V).trans (add_le_add (hB z) le_rfl)) 2
  have hint : Integrable (fun z => (T.val z - V) ^ 2) (sampleLaw (uniformTernaryParameter a V F hF ha hp) n) :=
    (integrable_const ((B + |V|) ^ 2)).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hbound z)
  change _ = ∫⁻ z, ENNReal.ofReal ((T.val z - V) ^ 2) ∂sampleLaw (uniformTernaryParameter a V F hF ha hp) n
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  congr 1; symm
  have hem := encodeDesignResponse_measurable (d := d) (n := n) a
  have hint2 : Integrable (fun z => (T.val (encodeDesignResponse a z) - V) ^ 2)
      ((Measure.pi fun _ : Fin n => cubeVolume d).compProd (responseSampleIndexKernel n a V F hF)) :=
    (integrable_const ((B + |V|) ^ 2)).mono' (hm.comp hem).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hbound _)
  rw [← hmap, integral_map hem.aemeasurable hm.aestronglyMeasurable, Measure.integral_compProd hint2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => responseSampleIndexKernel_integral n a V F hF x (fun i y => hp (x i) y) _)

end NearlyMinimax
