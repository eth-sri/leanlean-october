module

public import NearlyMinimax.HighPriorModel
public import NearlyMinimax.LowMixtureLaw
public import Mathlib.Probability.Kernel.Composition.WithDensity

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
namespace NearlyMinimax
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem highRawDensityMass_mem_Icc {d : ℕ} (p : Covariate d → ℝ) (hp : Measurable p)
    (a b : ℝ) (ha : 0 < a) (hb : ∀ᵐ x ∂cubeVolume d, a ≤ p x ∧ p x ≤ b) :
    highRawDensityMass p ∈ Icc a b := by
  letI := cubeVolume_isProbability d
  have hi : Integrable p (cubeVolume d) := (integrable_const b).mono' hp.aestronglyMeasurable
    (hb.mono fun x hx => by rw [Real.norm_eq_abs, abs_of_nonneg (ha.le.trans hx.1)]; exact hx.2)
  exact ⟨by simpa [highRawDensityMass] using integral_mono_ae (integrable_const a) hi (hb.mono fun _ h => h.1),
    by simpa [highRawDensityMass] using integral_mono_ae hi (integrable_const b) (hb.mono fun _ h => h.2)⟩

theorem normalizedDensityTernaryParameter_design_probability {d : ℕ} (p : Covariate d → ℝ)
    (hp : Measurable p) (a b : ℝ) (ha : 0 < a) (hb : ∀ᵐ x ∂cubeVolume d, a ≤ p x ∧ p x ≤ b) :
    IsProbabilityMeasure ((cubeVolume d).withDensity (fun x => ENNReal.ofReal (highNormalizedDensity p x))) := by
  letI := cubeVolume_isProbability d
  have hi : Integrable p (cubeVolume d) := (integrable_const b).mono' hp.aestronglyMeasurable
    (hb.mono fun x hx => by rw [Real.norm_eq_abs, abs_of_nonneg (ha.le.trans hx.1)]; exact hx.2)
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ]
  simpa using highNormalizedDensity_normalized p hi (hb.mono fun _ h => ha.le.trans h.1)
    (ha.trans_le (highRawDensityMass_mem_Icc p hp a b ha hb).1)

def highSampleLikelihood {d : ℕ} (n : ℕ) (a V : ℝ) (p F : Covariate d → ℝ)
    (z : (Fin n → Covariate d) × (Fin n → Fin 3)) : ℝ :=
  (∏ i, p (z.1 i)) / highRawDensityMass p ^ n * ∏ i, ternaryMass a (F (z.1 i)) V (z.2 i)

private theorem probability_pi_withDensity {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ≥0∞) (hf : Measurable f)
    (hprob : IsProbabilityMeasure (μ.withDensity f)) (n : ℕ) :
    Measure.pi (fun _ : Fin n => μ.withDensity f) =
      (Measure.pi (fun _ : Fin n => μ)).withDensity (fun x => ∏ i, f (x i)) := by
  letI := hprob
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have he (x : Fin n → α) : (Set.pi Set.univ s).indicator (fun x => ∏ i, f (x i)) x = ∏ i, (s i).indicator f (x i) := by
    by_cases h : ∀ i, x i ∈ s i
    · simp [Set.indicator_of_mem, Set.mem_pi, h]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _), Set.indicator_of_notMem]
      simpa only [Set.mem_pi, Set.mem_univ, forall_true_left] using not_forall.mpr ⟨i, hi⟩
  simp_rw [he]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ (iIndepFun_pi fun i => (hf.indicator (hs i)).aemeasurable)
    fun i => (hf.indicator (hs i)).comp (measurable_pi_apply i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [(measurePreserving_eval (fun _ : Fin n => μ) i).lintegral_comp (hf.indicator (hs i)),
    lintegral_indicator (hs i), withDensity_apply _ (hs i)]

private theorem responseSampleIndexKernel_eq_withDensity {α : Type*} [MeasurableSpace α]
    (n : ℕ) (a V : ℝ) (F : α → ℝ) (hF : Measurable F) :
    responseSampleIndexKernel n a V F hF =
      (Kernel.const (Fin n → α) (Measure.count : Measure (Fin n → Fin 3))).withDensity
        (fun x y => ENNReal.ofReal (∏ i, ternaryMass a (F (x i)) V (y i))) := by
  have hq : Measurable (fun z : (Fin n → α) × (Fin n → Fin 3) =>
      ENNReal.ofReal (∏ i, ternaryMass a (F (z.1 i)) V (z.2 i))) := by
    apply measurable_from_prod_countable_left; intro y; apply ENNReal.measurable_ofReal.comp
    exact Finset.measurable_prod _ fun i _ =>
      ternaryMass_measurable_comp a V (fun x : Fin n → α => F (x i)) (hF.comp (measurable_pi_apply i)) (y i)
  ext x : 1; rw [Kernel.withDensity_apply _ hq]
  simp only [Kernel.const_apply, count_withDensity, Measure.sum_fintype, responseSampleIndexKernel_apply]

theorem highSample_index_density {d : ℕ} (n : ℕ) (p F : Covariate d → ℝ)
    (hp : Measurable p) (hF : Measurable F) (a V : ℝ)
    (hdesign : IsProbabilityMeasure ((cubeVolume d).withDensity (fun x => ENNReal.ofReal (highNormalizedDensity p x))))
    (hraw : ∀ x, 0 ≤ p x) (hm : 0 < highRawDensityMass p) (hq0 : ∀ x y, 0 ≤ ternaryMass a (F x) V y) :
    ((Measure.pi (fun _ : Fin n => (cubeVolume d).withDensity (fun x => ENNReal.ofReal (highNormalizedDensity p x)))).compProd
      (responseSampleIndexKernel n a V F hF)) =
    ((Measure.pi (fun _ : Fin n => cubeVolume d)).prod (Measure.count : Measure (Fin n → Fin 3))).withDensity
      (fun z => ENNReal.ofReal (highSampleLikelihood n a V p F z)) := by
  let _ := cubeVolume_isProbability d
  have hf : Measurable (fun x => ENNReal.ofReal (highNormalizedDensity p x)) :=
    ENNReal.measurable_ofReal.comp (highNormalizedDensity_measurable p hp)
  have hq : Measurable (fun z : (Fin n → Covariate d) × (Fin n → Fin 3) =>
      ENNReal.ofReal (∏ i, ternaryMass a (F (z.1 i)) V (z.2 i))) := by
    apply measurable_from_prod_countable_left; intro y; apply ENNReal.measurable_ofReal.comp
    exact Finset.measurable_prod _ fun i _ =>
      ternaryMass_measurable_comp a V (fun x : Fin n → Covariate d => F (x i)) (hF.comp (measurable_pi_apply i)) (y i)
  let _ := Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel
    (f := fun (x : Fin n → Covariate d) (y : Fin n → Fin 3) => ENNReal.ofReal (∏ i, ternaryMass a (F (x i)) V (y i)))
    (Kernel.const (Fin n → Covariate d) (Measure.count : Measure (Fin n → Fin 3))) (fun _ _ => ENNReal.ofReal_ne_top)
  rw [probability_pi_withDensity (cubeVolume d) _ hf hdesign n, responseSampleIndexKernel_eq_withDensity,
    Measure.withDensity_compProd_withDensity
      (f := fun x : Fin n → Covariate d => ∏ i, ENNReal.ofReal (highNormalizedDensity p (x i)))
      (g := fun (x : Fin n → Covariate d) (y : Fin n → Fin 3) => ENNReal.ofReal (∏ i, ternaryMass a (F (x i)) V (y i)))
      (Finset.measurable_prod _ fun i _ => hf.comp (measurable_pi_apply i)) hq,
    Measure.compProd_const]
  congr 1; funext z
  have hpn (i : Fin n) : 0 ≤ highNormalizedDensity p (z.1 i) := div_nonneg (hraw (z.1 i)) hm.le
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => hpn i, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => hpn i)]
  congr 1; simp [highSampleLikelihood, highNormalizedDensity, Finset.prod_div_distrib]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem highRawDensityMass_joint_measurable {d : ℕ} (p : Ω → Covariate d → ℝ) (hp : Measurable (Function.uncurry p)) :
    Measurable (fun ω => highRawDensityMass (p ω)) := by
  letI := cubeVolume_isProbability d; exact hp.stronglyMeasurable.integral_prod_right.measurable

theorem ternaryMass_joint_measurable {α : Type*} [MeasurableSpace α] (a V : ℝ) (F : α → ℝ) (hF : Measurable F) :
    Measurable (fun z : α × Fin 3 => ternaryMass a (F z.1) V z.2) :=
  measurable_from_prod_countable_left fun y => ternaryMass_measurable_comp a V F hF y

theorem highSampleLikelihood_joint_measurable {d : ℕ} (n : ℕ) (a V : ℝ) (p F : Ω → Covariate d → ℝ)
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F)) :
    Measurable (fun z : Ω × ((Fin n → Covariate d) × (Fin n → Fin 3)) => highSampleLikelihood n a V (p z.1) (F z.1) z.2) := by
  have hx (i : Fin n) : Measurable (fun z : Ω × ((Fin n → Covariate d) × (Fin n → Fin 3)) => (z.1, z.2.1 i)) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
  exact ((Finset.measurable_prod _ fun i _ => hp.comp (hx i)).div
    (((highRawDensityMass_joint_measurable p hp).comp measurable_fst).pow_const n)).mul
    (Finset.measurable_prod _ fun i _ => (ternaryMass_joint_measurable a V (Function.uncurry F) hF).comp
      ((hx i).prodMk ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))))

def highSampleReference (d n : ℕ) : Measure ((Fin n → Covariate d) × (Fin n → Fin 3)) :=
  (Measure.pi (fun _ : Fin n => cubeVolume d)).prod Measure.count

instance highSampleReference_isFinite (d n : ℕ) : IsFiniteMeasure (highSampleReference d n) := by
  letI := cubeVolume_isProbability d; unfold highSampleReference; infer_instance

def highSampleIndexKernel {d : ℕ} (n : ℕ) (a V : ℝ) (p F : Ω → Covariate d → ℝ)
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F)) :
    Kernel Ω ((Fin n → Covariate d) × (Fin n → Fin 3)) :=
  (Kernel.const Ω (highSampleReference d n)).withDensity (fun ω z => ENNReal.ofReal (highSampleLikelihood n a V (p ω) (F ω) z))

theorem highSampleIndexKernel_apply {d : ℕ} (n : ℕ) (a V : ℝ) (p F : Ω → Covariate d → ℝ)
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F)) (ω : Ω) :
    highSampleIndexKernel n a V p F hp hF ω =
      (highSampleReference d n).withDensity (fun z => ENNReal.ofReal (highSampleLikelihood n a V (p ω) (F ω) z)) := by
  have hl : Measurable (Function.uncurry (fun ω z => ENNReal.ofReal (highSampleLikelihood n a V (p ω) (F ω) z))) :=
    ENNReal.measurable_ofReal.comp (highSampleLikelihood_joint_measurable n a V p F hp hF)
  exact Kernel.withDensity_apply _ hl ω

theorem highSampleIndexKernel_markov {d : ℕ} (n : ℕ) (a V : ℝ) (p F : Ω → Covariate d → ℝ)
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F))
    (aRaw bRaw : ℝ) (haRaw : 0 < aRaw) (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw)
    (ha : a ≠ 0) (hq : ∀ ω x y, 0 ≤ ternaryMass a (F ω x) V y) :
    IsMarkovKernel (highSampleIndexKernel n a V p F hp hF) := ⟨fun ω => by
  have hd := normalizedDensityTernaryParameter_design_probability (p ω) hp.of_uncurry_left aRaw bRaw haRaw (Filter.Eventually.of_forall (hraw ω))
  letI := hd; letI := responseSampleIndexKernel_markov n a V (F ω) hF.of_uncurry_left ha (hq ω)
  have hm : 0 < highRawDensityMass (p ω) := haRaw.trans_le (highRawDensityMass_mem_Icc (p ω) hp.of_uncurry_left aRaw bRaw haRaw (Filter.Eventually.of_forall (hraw ω))).1
  rw [highSampleIndexKernel_apply, highSampleReference, ← highSample_index_density n (p ω) (F ω) hp.of_uncurry_left hF.of_uncurry_left a V hd (fun x => haRaw.le.trans (hraw ω x).1) hm (hq ω)]
  infer_instance⟩

def highRealSampleKernel {d : ℕ} (n : ℕ) (a V : ℝ) (p F : Ω → Covariate d → ℝ)
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F)) : Kernel Ω (Fin n → Observation d) :=
  (highSampleIndexKernel n a V p F hp hF).map (encodeDesignResponse a)

theorem highRealSampleKernel_apply {d : ℕ} (n : ℕ) (a V : ℝ) (p F : Ω → Covariate d → ℝ)
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F)) (ω : Ω) :
    highRealSampleKernel n a V p F hp hF ω = (highSampleIndexKernel n a V p F hp hF ω).map (encodeDesignResponse a) :=
  Kernel.map_apply _ (encodeDesignResponse_measurable a) ω

theorem highRealSampleKernel_markov {d : ℕ} (n : ℕ) (a V : ℝ) (p F : Ω → Covariate d → ℝ)
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F))
    (aRaw bRaw : ℝ) (haRaw : 0 < aRaw) (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw)
    (ha : a ≠ 0) (hq : ∀ ω x y, 0 ≤ ternaryMass a (F ω x) V y) :
    IsMarkovKernel (highRealSampleKernel n a V p F hp hF) := by
  letI := highSampleIndexKernel_markov n a V p F hp hF aRaw bRaw haRaw hraw ha hq
  exact Kernel.IsMarkovKernel.map _ (encodeDesignResponse_measurable a)

theorem highRealSampleKernel_eq_sampleLaw {d : ℕ} (n : ℕ) (a V : ℝ) (p F : Ω → Covariate d → ℝ)
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F))
    (aRaw bRaw : ℝ) (haRaw : 0 < aRaw) (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw)
    (ha : a ≠ 0) (hq : ∀ ω x y, 0 ≤ ternaryMass a (F ω x) V y) (ω : Ω) :
    highRealSampleKernel n a V p F hp hF ω =
      sampleLaw (normalizedDensityTernaryParameter (p ω) (F ω) a V hF.of_uncurry_left ha (hq ω)) n := by
  letI := cubeVolume_isProbability d
  have hpω : Measurable (p ω) := hp.of_uncurry_left
  have hFω : Measurable (F ω) := hF.of_uncurry_left
  have hd := normalizedDensityTernaryParameter_design_probability (p ω) hpω aRaw bRaw haRaw (Filter.Eventually.of_forall (hraw ω))
  letI := hd; letI := responseIndexKernel_markov a V (F ω) hFω ha (hq ω)
  letI := ternaryErrorKernel_markov a V (F ω) hFω ha (hq ω); letI := responseSampleIndexKernel_markov n a V (F ω) hFω ha (hq ω)
  have hm : 0 < highRawDensityMass (p ω) := haRaw.trans_le (highRawDensityMass_mem_Icc (p ω) hpω aRaw bRaw haRaw (Filter.Eventually.of_forall (hraw ω))).1
  rw [highRealSampleKernel_apply, highSampleIndexKernel_apply, highSampleReference,
    ← highSample_index_density n (p ω) (F ω) hpω hFω a V hd (fun x => haRaw.le.trans (hraw ω x).1) hm (hq ω)]
  have henc : Measurable (fun z : Covariate d × Fin 3 => (z.1, ternaryValue a z.2)) :=
    measurable_fst.prodMk ((measurable_of_countable _).comp measurable_snd)
  have hobs : (((cubeVolume d).withDensity (fun x => ENNReal.ofReal (highNormalizedDensity (p ω) x))).compProd
      (responseIndexKernel a V (F ω) hFω)).map (fun z : Covariate d × Fin 3 => (z.1, ternaryValue a z.2)) =
      observationLaw (normalizedDensityTernaryParameter (p ω) (F ω) a V hFω ha (hq ω)) := by
    have hreal : Measurable (fun z : Covariate d × ℝ => (z.1, F ω z.1 + z.2)) := measurable_fst.prodMk ((hFω.comp measurable_fst).add measurable_snd)
    ext s hs
    rw [Measure.map_apply henc hs, observationLaw]
    change _ = (((cubeVolume d).withDensity (fun x => ENNReal.ofReal (highNormalizedDensity (p ω) x))).compProd
      (ternaryErrorKernel a V (F ω) hFω)).map (fun z : Covariate d × ℝ => (z.1, F ω z.1 + z.2)) s
    rw [Measure.map_apply hreal hs, Measure.compProd_apply (hs.preimage henc), Measure.compProd_apply (hs.preimage hreal)]
    refine lintegral_congr fun x => ?_
    simp only [responseIndexKernel_apply, ternaryErrorKernel_apply, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun y _ => congrArg _ ?_
    have hSreal : MeasurableSet {u : ℝ | (x, F ω x + u) ∈ s} := hs.preimage (measurable_const.prodMk (measurable_const.add measurable_id))
    have hSindex : MeasurableSet {u : Fin 3 | (x, ternaryValue a u) ∈ s} := hs.preimage (measurable_const.prodMk (measurable_of_countable _))
    change Measure.dirac y {u : Fin 3 | (x, ternaryValue a u) ∈ s} = Measure.dirac (ternaryValue a y - F ω x) {u : ℝ | (x, F ω x + u) ∈ s}
    rw [Measure.dirac_apply' _ hSindex, Measure.dirac_apply' _ hSreal]
    by_cases h : (x, ternaryValue a y) ∈ s <;> simp [Set.indicator, show F ω x + (ternaryValue a y - F ω x) = ternaryValue a y by ring, h]
  have hsingle : MeasurePreserving (fun z : Covariate d × Fin 3 => (z.1, ternaryValue a z.2)) _ _ := ⟨henc, hobs⟩
  let _ : IsProbabilityMeasure (observationLaw (normalizedDensityTernaryParameter (p ω) (F ω) a V hFω ha (hq ω))) := by
    rw [← hsingle.map_eq]; infer_instance
  have h := (measurePreserving_pi _ _ fun _ : Fin n => hsingle).map_eq
  rw [← responseSampleIndexKernel_joint_map _ n a V (F ω) hFω ha (hq ω), Measure.map_map] at h
  · exact h
  · exact Measurable.of_eval fun i => henc.comp (measurable_pi_apply i)
  · fun_prop

end NearlyMinimax
