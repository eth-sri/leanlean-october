module

public import NearlyMinimax.LowSmoothnessLower

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NearlyMinimax

section
/-! Raw-density normalization for the manuscript's high-smoothness prior.
The mass-concentration guard is a scalar event; density normalization and
original density bounds are consequences proved here. -/

open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

section
variable {d : ℕ} {C : ModelConstants d} {M cm m p : ℝ} (hM : 2 ≤ M) (hcm : 0 ≤ cm)
  (hcmU : cm ≤ 1 / C.densityUpper) (hm : |m - 1| ≤ cm / M)
include hM hcm hcmU hm

theorem high_raw_mass_lower : 1 / 2 ≤ m := by
  have hcm1 : cm ≤ 1 := by
    apply hcmU.trans
    exact (div_le_one (lt_trans (by norm_num) C.one_lt_densityUpper)).mpr C.one_lt_densityUpper.le
  have hhalf : cm / M ≤ 1 / 2 := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith
  grind

theorem high_normalized_density_interval
    (hp : C.densityLower + 1 / M ≤ p ∧ p ≤ C.densityUpper - 1 / M) :
    C.densityLower ≤ p / m ∧ p / m ≤ C.densityUpper := by
  have hU : 0 < C.densityUpper := lt_trans (by norm_num) C.one_lt_densityUpper
  have hM0 : 0 < M := by linarith
  have hm0 : 0 < m := lt_of_lt_of_le (by norm_num) (high_raw_mass_lower hM hcm hcmU hm)
  have hcmprod : C.densityUpper * cm ≤ 1 := by
    have h := (le_div_iff₀ hU).mp hcmU
    nlinarith
  have hLcm : C.densityLower * cm ≤ 1 := by
    have hLU :=
      C.densityLower_lt_one.le.trans C.one_lt_densityUpper.le
    nlinarith
  have hmass := abs_le.mp hm
  have hmulU : C.densityUpper * (cm / M) ≤ 1 / M := by
    have h := div_le_div_of_nonneg_right hcmprod hM0.le
    grind
  have hmulL : C.densityLower * (cm / M) ≤ 1 / M := by
    have h := div_le_div_of_nonneg_right hLcm hM0.le
    grind
  constructor
  · apply (le_div_iff₀ hm0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hmass.2 C.densityLower_pos.le]
  · apply (div_le_iff₀ hm0).mpr
    nlinarith

def highRawDensityMass (p : Covariate d → ℝ) : ℝ :=
  ∫ x, p x ∂cubeVolume d

def highNormalizedDensity (p : Covariate d → ℝ) (x : Covariate d) : ℝ :=
  p x / highRawDensityMass p

omit hM hcm hcmU hm

theorem highNormalizedDensity_measurable {p : Covariate d → ℝ}
    (hp : Measurable p) : Measurable (highNormalizedDensity p) := hp.div_const _

theorem highNormalizedDensity_normalized {p : Covariate d → ℝ}
    (hp : Integrable p (cubeVolume d)) (hp0 : 0 ≤ᵐ[cubeVolume d] p)
    (hm : 0 < highRawDensityMass p) :
    (∫⁻ x, ENNReal.ofReal (highNormalizedDensity p x) ∂cubeVolume d) = 1 := by
  unfold highNormalizedDensity
  rw [← ofReal_integral_eq_lintegral_ofReal (hp.div_const _) (hp0.mono
    (fun x hx => div_nonneg hx hm.le)), integral_div]
  change ENNReal.ofReal (highRawDensityMass p / highRawDensityMass p) = 1
  simp only [div_self hm.ne', ENNReal.ofReal_one]

include hM hcm hcmU

end

/-- Actual ternary regression model with a normalized, nonuniform design. -/
def normalizedDensityTernaryParameter {d : ℕ} (p F : Covariate d → ℝ)
    {a V : ℝ} (hF : Measurable F) (ha : a ≠ 0)
    (hp : ∀ x y, 0 ≤ ternaryMass a (F x) V y) : RegressionParameter d where
  density := highNormalizedDensity p
  regression := F
  variance := V
  errors := ternaryErrorKernel a V hF
  errors_markov := ternaryErrorKernel_markov hF ha hp

end

section
/-! Genuine normalized high-prior observation laws. Positivity of the raw
 density makes every raw state a probability experiment; the exceptional
 mass-concentration event is not needed for probability normalization. -/

set_option backward.isDefEq.respectTransparency false

section
variable {d : ℕ} {p : Covariate d → ℝ} (hp : Measurable p) {a b : ℝ} (ha : 0 < a)
  (hb : ∀ᵐ x ∂cubeVolume d, a ≤ p x ∧ p x ≤ b)
include hp ha hb

theorem highRawDensity_integrable_of_interval :
    Integrable p (cubeVolume d) := by
  let _ := cubeVolume_isProbability d
  apply (integrable_const b).mono' hp.aestronglyMeasurable
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (ha.le.trans hx.1)]
  order

theorem highRawDensityMass_mem_Icc :
    highRawDensityMass p ∈ Icc a b := by
  let _ := cubeVolume_isProbability d
  have hi := highRawDensity_integrable_of_interval hp ha hb
  constructor
  · simpa [highRawDensityMass] using
      integral_mono_ae (integrable_const a) hi (hb.mono fun x hx => hx.1)
  · simpa [highRawDensityMass] using
      integral_mono_ae hi (integrable_const b) (hb.mono fun x hx => hx.2)

theorem normalizedDensityTernaryParameter_design_probability :
    IsProbabilityMeasure ((cubeVolume d).withDensity
      (fun x => ENNReal.ofReal (highNormalizedDensity p x))) := by
  let _ := cubeVolume_isProbability d
  constructor
  rw [withDensity_apply _ MeasurableSet.univ]
  simpa using highNormalizedDensity_normalized (highRawDensity_integrable_of_interval hp ha hb)
    (hb.mono fun x hx => ha.le.trans hx.1) (ha.trans_le (highRawDensityMass_mem_Icc hp ha hb).1)

end

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {f : α → ℝ≥0∞} (hf : Measurable f) (hprob : IsProbabilityMeasure (μ.withDensity f))
  {d : ℕ} {p : Covariate d → ℝ}
  (hdesign : IsProbabilityMeasure ((cubeVolume d).withDensity (fun x => ENNReal.ofReal (highNormalizedDensity p x))))
  {n : ℕ} (a V : ℝ) {F : Covariate d → ℝ} {hF : Measurable F} {ha : a ≠ 0}
  {hp : ∀ x y, 0 ≤ ternaryMass a (F x) V y}
include hdesign

theorem normalizedDensityTernaryParameter_sample_index_map :
    ((Measure.pi (fun _ : Fin n => (cubeVolume d).withDensity (fun x => ENNReal.ofReal (highNormalizedDensity p x)))).compProd
      (responseSampleIndexKernel n a V hF)).map (encodeDesignResponse a) =
      sampleLaw (normalizedDensityTernaryParameter p F hF ha hp) n := by
  let _ := cubeVolume_isProbability d
  let _ := hdesign
  let _ := responseIndexKernel_markov hF ha hp
  let _ := responseSampleIndexKernel_markov n hF ha hp
  have hsingle : MeasurePreserving
      (fun z : Covariate d × Fin 3 => (z.1, ternaryValue a z.2))
      (((cubeVolume d).withDensity (fun x => ENNReal.ofReal (highNormalizedDensity p x))).compProd (responseIndexKernel a V hF))
      (observationLaw (normalizedDensityTernaryParameter p F hF ha hp)) :=
    ⟨measurable_fst.prodMk ((measurable_of_countable _).comp measurable_snd),
      by
        let _ := cubeVolume_isProbability d
        let _ := hdesign
        let _ := responseIndexKernel_markov hF ha hp
        let _ := ternaryErrorKernel_markov hF ha hp
        have hencode : Measurable (fun z : Covariate d × Fin 3 => (z.1, ternaryValue a z.2)) :=
          measurable_fst.prodMk ((measurable_of_countable _).comp measurable_snd)
        have hreal : Measurable (fun z : Covariate d × ℝ => (z.1, F z.1 + z.2)) :=
          measurable_fst.prodMk ((hF.comp measurable_fst).add measurable_snd)
        ext s hs
        rw [Measure.map_apply hencode hs, observationLaw]
        change _ = (((designLaw (normalizedDensityTernaryParameter p F hF ha hp)).compProd
          (ternaryErrorKernel a V hF)).map (fun z : Covariate d × ℝ => (z.1, F z.1 + z.2))) s
        rw [Measure.map_apply hreal hs]
        change _ = (((cubeVolume d).withDensity (fun x => ENNReal.ofReal (highNormalizedDensity p x))).compProd
          (ternaryErrorKernel a V hF)) ((fun z : Covariate d × ℝ => (z.1, F z.1 + z.2)) ⁻¹' s)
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
  let _ : IsProbabilityMeasure (observationLaw (normalizedDensityTernaryParameter p F hF ha hp)) := by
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

omit hdesign

include hf hprob in
/-- Density tensorization for a finite iid product, proved on measurable boxes. -/
theorem probability_pi_withDensity :
    Measure.pi (fun _ : Fin n => μ.withDensity f) =
      (Measure.pi (fun _ : Fin n => μ)).withDensity (fun x => ∏ i, f (x i)) := by
  let _ := hprob
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator]
  · have he (x : Fin n → α) :
        (Set.pi Set.univ s).indicator (fun x => ∏ i, f (x i)) x =
          ∏ i, (s i).indicator f (x i) := by
      by_cases h : ∀ i, x i ∈ s i
      · simp [Set.indicator_of_mem, Set.mem_pi, h]
      · obtain ⟨i, hi⟩ := not_forall.mp h
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi f)]
        apply Set.indicator_of_notMem
        simp only [Set.mem_pi, Set.mem_univ, forall_true_left]
        exact not_forall.mpr ⟨i, hi⟩
    simp_rw [he]
    have hG := fun i => hf.indicator (hs i)
    change (∫⁻ x, ∏ i, (fun i => (s i).indicator f) i (x i) ∂Measure.pi (fun _ : Fin n => μ)) = _
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _
      (iIndepFun_pi (fun i => (hG i).aemeasurable))
      (fun i => (hG i).comp (measurable_pi_apply i))]
    apply Finset.prod_congr rfl
    intro i _
    rw [(measurePreserving_eval (fun _ : Fin n => μ) i).lintegral_comp (hG i)]
    change (∫⁻ b, (s i).indicator f b ∂μ) = _
    simp [*]
  · exact MeasurableSet.univ_pi hs

def highSampleLikelihood
    (p F : Covariate d → ℝ) (z : (Fin n → Covariate d) × (Fin n → Fin 3)) : ℝ :=
  (∏ i, p (z.1 i)) / highRawDensityMass p ^ n *
    ∏ i, ternaryMass a (F (z.1 i)) V (z.2 i)

/-- Exact iid sample density with the raw mass raised to the sample size. -/
theorem highSample_index_density {p F : Covariate d → ℝ}
    (hp : Measurable p) (hF : Measurable F) {a V : ℝ}
    (hdesign : IsProbabilityMeasure ((cubeVolume d).withDensity
      (fun x => ENNReal.ofReal (highNormalizedDensity p x))))
    (hraw : ∀ x, 0 ≤ p x) (hm : 0 < highRawDensityMass p)
    (hq0 : ∀ x y, 0 ≤ ternaryMass a (F x) V y) :
    ((Measure.pi (fun _ : Fin n => (cubeVolume d).withDensity
      (fun x => ENNReal.ofReal (highNormalizedDensity p x)))).compProd
      (responseSampleIndexKernel n a V hF)) =
    ((Measure.pi (fun _ : Fin n => cubeVolume d)).prod
      (Measure.count : Measure (Fin n → Fin 3))).withDensity
        (fun z => ENNReal.ofReal (highSampleLikelihood a V p F z)) := by
  let _ := cubeVolume_isProbability d
  have hf : Measurable (fun x => ENNReal.ofReal (highNormalizedDensity p x)) :=
    ENNReal.measurable_ofReal.comp (highNormalizedDensity_measurable hp)
  have hq : Measurable (fun z : (Fin n → Covariate d) × (Fin n → Fin 3) =>
      ENNReal.ofReal (∏ i, ternaryMass a (F (z.1 i)) V (z.2 i))) := by
    apply measurable_from_prod_countable_left
    intro y
    apply ENNReal.measurable_ofReal.comp
    exact Finset.measurable_prod _ (fun i _ =>
      ternaryMass_measurable_comp
        (hF.comp (measurable_pi_apply i)))
  let _ := Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel
    (f := fun x y => ENNReal.ofReal (∏ i, ternaryMass a (F (x i)) V (y i)))
    (Kernel.const (Fin n → Covariate d) (Measure.count : Measure (Fin n → Fin 3)))
    (fun _ _ => ENNReal.ofReal_ne_top)
  have responseSampleIndexKernel_eq_withDensity :
      responseSampleIndexKernel n a V hF =
        (Kernel.const (Fin n → (Covariate d)) (Measure.count : Measure (Fin n → Fin 3))).withDensity
          (fun x y => ENNReal.ofReal (∏ i, ternaryMass a (F (x i)) V (y i))) := by
    let α := Covariate d
    have hq : Measurable (fun z : (Fin n → α) × (Fin n → Fin 3) =>
        ENNReal.ofReal (∏ i, ternaryMass a (F (z.1 i)) V (z.2 i))) := by
      apply measurable_from_prod_countable_left
      intro y
      apply ENNReal.measurable_ofReal.comp
      exact Finset.measurable_prod _ (fun i _ =>
        ternaryMass_measurable_comp
          (hF.comp (measurable_pi_apply i)))
    ext x : 1
    rw [Kernel.withDensity_apply _ hq]
    simp only [Kernel.const_apply, count_withDensity, Measure.sum_fintype,
      responseSampleIndexKernel_apply]
  rw [probability_pi_withDensity hf hdesign,
    responseSampleIndexKernel_eq_withDensity,
    Measure.withDensity_compProd_withDensity
      (f := fun x : Fin n → Covariate d => ∏ i, ENNReal.ofReal (highNormalizedDensity p (x i)))
      (g := fun (x : Fin n → Covariate d) (y : Fin n → Fin 3) => ENNReal.ofReal (∏ i, ternaryMass a (F (x i)) V (y i)))
      (Finset.measurable_prod _ (fun i _ => hf.comp (measurable_pi_apply i))) hq,
    Measure.compProd_const]
  congr 1
  funext z
  have hpn (i : Fin n) : 0 ≤ highNormalizedDensity p (z.1 i) :=
    div_nonneg (hraw (z.1 i)) hm.le
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hpn i),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg (fun i _ => hpn i))]
  congr 1
  simp [highSampleLikelihood, highNormalizedDensity, Finset.prod_div_distrib]
end

section
/-! Jointly measurable, normalized high-prior experiments over arbitrary raw states. -/

set_option backward.isDefEq.respectTransparency false

variable {Ω : Type*} [MeasurableSpace Ω]

theorem highRawDensityMass_joint_measurable {d : ℕ} {p : Ω → Covariate d → ℝ}
    (hp : Measurable (Function.uncurry p)) :
    Measurable (fun ω => highRawDensityMass (p ω)) := by
  let _ := cubeVolume_isProbability d
  exact hp.stronglyMeasurable.integral_prod_right.measurable

section
variable {d : ℕ} (n : ℕ) {α : Type*} [MeasurableSpace α] (a V : ℝ)

theorem ternaryMass_joint_measurable
    {F : α → ℝ} (hF : Measurable F) :
    Measurable (fun z : α × Fin 3 => ternaryMass a (F z.1) V z.2) := measurable_from_prod_countable_left fun y =>
    ternaryMass_measurable_comp hF

theorem highSampleLikelihood_joint_measurable
    {p F : Ω → Covariate d → ℝ} (hp : Measurable (Function.uncurry p))
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun z : Ω × ((Fin n → Covariate d) × (Fin n → Fin 3)) =>
      highSampleLikelihood a V (p z.1) (F z.1) z.2) := by
  have hx (i : Fin n) : Measurable
      (fun z : Ω × ((Fin n → Covariate d) × (Fin n → Fin 3)) => (z.1, z.2.1 i)) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
  have hy (i : Fin n) : Measurable
      (fun z : Ω × ((Fin n → Covariate d) × (Fin n → Fin 3)) => z.2.2 i) :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  exact ((Finset.measurable_prod _ (fun i _ => hp.comp (hx i))).div
    (((highRawDensityMass_joint_measurable hp).comp measurable_fst).pow_const n)).mul
    (Finset.measurable_prod _ (fun i _ =>
      (ternaryMass_joint_measurable a V hF).comp
        ((hx i).prodMk (hy i))))

end

/-- Fixed reference measure for the full design/finite-response experiment. -/
def highSampleReference (d n : ℕ) : Measure ((Fin n → Covariate d) × (Fin n → Fin 3)) :=
  (Measure.pi (fun _ : Fin n => cubeVolume d)).prod Measure.count

instance highSampleReference_isFinite (d n : ℕ) : IsFiniteMeasure (highSampleReference d n) := by
  let _ := cubeVolume_isProbability d
  unfold highSampleReference
  infer_instance

variable {d : ℕ} (n : ℕ) (a V : ℝ) {p F : Ω → Covariate d → ℝ}
  (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F))
  {aRaw bRaw : ℝ} (haRaw : 0 < aRaw) (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw)
  (ha : a ≠ 0) (hq : ∀ ω x y, 0 ≤ ternaryMass a (F ω x) V y)

/-- The joint sample kernel carries exactly the normalized raw likelihood. -/
def highSampleIndexKernel
    (hp : Measurable (Function.uncurry p))
    (hF : Measurable (Function.uncurry F)) :
    Kernel Ω ((Fin n → Covariate d) × (Fin n → Fin 3)) := by
  let _ := cubeVolume_isProbability d
  exact (Kernel.const Ω (highSampleReference d n)).withDensity
    (fun ω z => ENNReal.ofReal (highSampleLikelihood a V (p ω) (F ω) z))

theorem highSampleIndexKernel_apply
    (ω : Ω) :
    highSampleIndexKernel n a V hp hF ω =
      (highSampleReference d n).withDensity
        (fun z => ENNReal.ofReal (highSampleLikelihood a V (p ω) (F ω) z)) := by
  let _ := cubeVolume_isProbability d
  have hl : Measurable (Function.uncurry (fun ω z =>
      ENNReal.ofReal (highSampleLikelihood a V (p ω) (F ω) z))) :=
    ENNReal.measurable_ofReal.comp (highSampleLikelihood_joint_measurable n a V hp hF)
  change ((Kernel.const Ω (highSampleReference d n)).withDensity
    (fun ω z => ENNReal.ofReal (highSampleLikelihood a V (p ω) (F ω) z))) ω = _
  exact Kernel.withDensity_apply _ hl ω

include haRaw hraw ha hq

/-- This family is a probability kernel on every raw state, including states
outside the original-model density interval after normalization. -/
theorem highSampleIndexKernel_markov :
    IsMarkovKernel (highSampleIndexKernel n a V hp hF) := by
  constructor
  intro ω
  have hpω : Measurable (p ω) := hp.of_uncurry_left
  have hFω : Measurable (F ω) := hF.of_uncurry_left
  let hd := normalizedDensityTernaryParameter_design_probability hpω haRaw
    (Filter.Eventually.of_forall (hraw ω))
  let _ := hd
  let _ := responseSampleIndexKernel_markov n hFω ha (hq ω)
  rw [highSampleIndexKernel_apply, highSampleReference, ← highSample_index_density hpω hFω hd
    (fun x => haRaw.le.trans (hraw ω x).1)
      (haRaw.trans_le
        (highRawDensityMass_mem_Icc hpω haRaw
          (Filter.Eventually.of_forall (hraw ω))).1) (hq ω)]
  infer_instance

end

section
/-! Original real-response kernel and likelihood integrals for the high prior. -/

set_option backward.isDefEq.respectTransparency false
variable {Ω : Type*} [MeasurableSpace Ω]

variable {d : ℕ} (n : ℕ) (a V : ℝ) {p F : Ω → Covariate d → ℝ}
  (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F))
  {aRaw bRaw : ℝ} (haRaw : 0 < aRaw) (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw)
  (ha : a ≠ 0) (hq : ∀ ω x y, 0 ≤ ternaryMass a (F ω x) V y) {ω : Ω}

/-- The jointly Borel experiment on the original real observation space. -/
def highRealSampleKernel : Kernel Ω (Fin n → Observation d) :=
  (highSampleIndexKernel n a V hp hF).map (encodeDesignResponse a)

theorem highRealSampleKernel_apply :
    highRealSampleKernel n a V hp hF ω =
      (highSampleIndexKernel n a V hp hF ω).map (encodeDesignResponse a) :=
  Kernel.map_apply _ (encodeDesignResponse_measurable) ω

include haRaw hraw ha hq

variable {V}

theorem highRealSampleKernel_markov :
    IsMarkovKernel (highRealSampleKernel n a V hp hF) := by
  let _ := highSampleIndexKernel_markov n a V hp hF haRaw hraw ha hq
  exact Kernel.IsMarkovKernel.map _ (encodeDesignResponse_measurable)

/-- Each fiber is the actual original-model sample law. -/
theorem highRealSampleKernel_eq_sampleLaw :
    highRealSampleKernel n a V hp hF ω =
      sampleLaw (normalizedDensityTernaryParameter (p ω) (F ω) hF.of_uncurry_left ha (hq ω)) n := by
  rw [highRealSampleKernel_apply]
  have hpω : Measurable (p ω) := hp.of_uncurry_left
  have hFω : Measurable (F ω) := hF.of_uncurry_left
  have hd := normalizedDensityTernaryParameter_design_probability hpω haRaw
    (Filter.Eventually.of_forall (hraw ω))
  rw [highSampleIndexKernel_apply, highSampleReference, ← highSample_index_density hpω hFω hd
    (fun x => haRaw.le.trans (hraw ω x).1)
      (haRaw.trans_le
        (highRawDensityMass_mem_Icc hpω haRaw
          (Filter.Eventually.of_forall (hraw ω))).1) (hq ω)]
  exact normalizedDensityTernaryParameter_sample_index_map hd a V
end

section
/-! An actual original-model parameter path for every raw source state.
A fixed valid endpoint defines the path outside the time interval. -/

set_option backward.isDefEq.respectTransparency true
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

variable (T : ℝ) (hT : 0 ≤ T) (a v η : ℝ) (ha : a ≠ 0) (p F : Ω → Covariate d → ℝ)
  (hF : Measurable (Function.uncurry F))
  (hq : ∀ t ∈ Icc 0 T, ∀ ω x y, 0 ≤ ternaryMass a (F ω x) (v-η^2*t) y) (t : ℝ)

def highNormalizedParameterPath
    (ω : Ω) : RegressionParameter d :=
  if ht : t ∈ Icc 0 T then
    normalizedDensityTernaryParameter (p ω) (F ω) hF.of_uncurry_left ha (hq t ht ω)
  else
    @normalizedDensityTernaryParameter _ (p ω) (F ω) a v hF.of_uncurry_left ha
      (fun x y => by simpa using hq 0 ⟨le_rfl,hT⟩ ω x y)

theorem highNormalizedParameterPath_apply
    (ht : t ∈ Icc 0 T) (ω : Ω) :
    highNormalizedParameterPath T hT a v η ha p F hF hq t ω =
      normalizedDensityTernaryParameter (p ω) (F ω) hF.of_uncurry_left ha (hq t ht ω) := by
  unfold highNormalizedParameterPath
  simp [*]
end

section
/-! Genuine positive mass-power prior tilts and normalization cancellation. -/

set_option backward.isDefEq.respectTransparency false
variable {Ω : Type*} [MeasurableSpace Ω]

section
variable (μ : Measure Ω) (m : Ω → ℝ) (n : ℕ)

def massPowerNormalizer : ℝ :=
  ∫ ω, m ω ^ n ∂μ

def massPowerTilt : Measure Ω :=
  μ.withDensity (fun ω => ENNReal.ofReal (m ω ^ n / massPowerNormalizer μ m n))

end

section
variable (μ : Measure Ω) [IsProbabilityMeasure μ] {m : Ω → ℝ} (hm : Measurable m) (n : ℕ)
  {a b : ℝ} (ha : 0 < a) (hbound : ∀ ω, a ≤ m ω ∧ m ω ≤ b)
include hm ha hbound

theorem massPower_integrable : Integrable (fun ω => m ω ^ n) μ := by
  apply (integrable_const (b ^ n)).mono' (hm.pow_const n).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro ω
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (ha.le.trans (hbound ω).1) n)]
  exact pow_le_pow_left₀ (ha.le.trans (hbound ω).1) (hbound ω).2 n

theorem massPowerNormalizer_mem_Icc :
    massPowerNormalizer μ m n ∈ Icc (a ^ n) (b ^ n) := by
  have hi := massPower_integrable μ hm n ha hbound
  constructor
  · simpa [massPowerNormalizer] using integral_mono_ae (integrable_const (a ^ n)) hi
      (Filter.Eventually.of_forall (fun ω => pow_le_pow_left₀ ha.le (hbound ω).1 n))
  · simpa [massPowerNormalizer] using integral_mono_ae hi (integrable_const (b ^ n))
      (Filter.Eventually.of_forall (fun ω =>
        pow_le_pow_left₀ (ha.le.trans (hbound ω).1) (hbound ω).2 n))

theorem massPowerNormalizer_pos : 0 < massPowerNormalizer μ m n :=
  (pow_pos ha n).trans_le (massPowerNormalizer_mem_Icc μ hm n ha hbound).1

theorem massPowerTilt_isProbability : IsProbabilityMeasure (massPowerTilt μ m n) := by
  have hG := massPowerNormalizer_pos μ hm n ha hbound
  constructor
  rw [massPowerTilt, withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal ((massPower_integrable μ hm n ha hbound).div_const _)
    (Filter.Eventually.of_forall (fun ω =>
      div_nonneg (pow_nonneg (ha.le.trans (hbound ω).1) n) hG.le)), integral_div]
  change ENNReal.ofReal (massPowerNormalizer μ m n / massPowerNormalizer μ m n) = 1
  rw [div_self hG.ne', ENNReal.ofReal_one]

end

section
variable {Α : Type*} [MeasurableSpace Α] {μ ν : Measure Ω} {m : Ω → ℝ} (hm : Measurable m)
  {n : ℕ} (hlaw : μ.map m = ν.map m)
include hm hlaw in
/-- Equality of actual mass laws makes the power normalizer time independent. -/
theorem massPowerNormalizer_eq_of_massLaw :
    massPowerNormalizer μ m n = massPowerNormalizer ν m n := by
  have hμ := integral_map_of_stronglyMeasurable (μ := μ) hm
    ((measurable_id.pow_const n : Measurable (fun x : ℝ => x ^ n)).stronglyMeasurable)
  rw [hlaw] at hμ
  exact hμ.symm.trans
    (integral_map_of_stronglyMeasurable (μ := ν) hm
      ((measurable_id.pow_const n : Measurable (fun x : ℝ => x ^ n)).stronglyMeasurable))

/-- Pushing a pullback density forward gives the density of the pushed-forward law. -/
theorem map_withDensity_pullback
    {m : Ω → Α} (hm : Measurable m)
    {f : Α → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (fun ω => f (m ω))).map m = (μ.map m).withDensity f := by
  apply Measure.ext_of_lintegral
  intro G hG
  have hfm : Measurable (fun ω => f (m ω)) := hf.comp hm
  have hGm : Measurable (fun ω => G (m ω)) := hG.comp hm
  rw [lintegral_map hG hm,
    lintegral_withDensity_eq_lintegral_mul _ hfm hGm,
    lintegral_withDensity_eq_lintegral_mul _ hf hG,
    lintegral_map (hf.mul hG) hm]
  rfl

include hm hlaw

end

section
variable {d : ℕ} (n : ℕ) (a V : ℝ) (p F : Covariate d → ℝ) (hm : highRawDensityMass p ≠ 0)
  (z : (Fin n → Covariate d) × (Fin n → Fin 3))

/-- The unnormalized product likelihood appearing in the weak generator. -/
def highRawSampleLikelihood : ℝ :=
  ∏ i, p (z.1 i) * ternaryMass a (F (z.1 i)) V (z.2 i)

theorem highRawSampleLikelihood_joint_measurable
    {p F : Ω → Covariate d → ℝ} (hp : Measurable (Function.uncurry p))
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun z : Ω × ((Fin n → Covariate d) × (Fin n → Fin 3)) =>
      highRawSampleLikelihood n a V (p z.1) (F z.1) z.2) := by
  have hx (i : Fin n) : Measurable
      (fun z : Ω × ((Fin n → Covariate d) × (Fin n → Fin 3)) => (z.1, z.2.1 i)) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
  have hy (i : Fin n) : Measurable
      (fun z : Ω × ((Fin n → Covariate d) × (Fin n → Fin 3)) => z.2.2 i) :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  exact Finset.measurable_prod _ (fun i _ => (hp.comp (hx i)).mul
    ((ternaryMass_joint_measurable a V hF).comp ((hx i).prodMk (hy i))))

include hm

variable {p}

theorem highSampleLikelihood_mass_cancellation :
    highRawDensityMass p ^ n * highSampleLikelihood a V p F z =
      highRawSampleLikelihood n a V p F z := by
  simp only [highSampleLikelihood, highRawSampleLikelihood, Finset.prod_mul_distrib]
  field_simp

end

instance highSampleIndexKernel_isSFinite {d : ℕ} (n : ℕ) (a V : ℝ)
    (p F : Ω → Covariate d → ℝ) (hp : Measurable (Function.uncurry p))
    (hF : Measurable (Function.uncurry F)) : IsSFiniteKernel (highSampleIndexKernel n a V hp hF) := by
  change IsSFiniteKernel ((Kernel.const Ω (highSampleReference d n)).withDensity
    (fun ω z => ENNReal.ofReal (highSampleLikelihood a V (p ω) (F ω) z)))
  exact Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel _ (fun _ _ => ENNReal.ofReal_ne_top)

/-- The actual tilted-prior/sample measure has the raw product likelihood
 divided only by the prior normalizer. -/
theorem massPowerTilt_highSample_compProd {d : ℕ} {ν : Measure Ω} [IsProbabilityMeasure ν]
    {n : ℕ} {a V : ℝ} {p F : Ω → Covariate d → ℝ}
    {hp : Measurable (Function.uncurry p)} {hF : Measurable (Function.uncurry F)}
    {aRaw bRaw : ℝ} (haRaw : 0 < aRaw)
    (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw) :
    (massPowerTilt ν (fun ω => highRawDensityMass (p ω)) n).compProd
      (highSampleIndexKernel n a V hp hF) =
      (ν.prod (highSampleReference d n)).withDensity (fun z =>
        ENNReal.ofReal (highRawSampleLikelihood n a V (p z.1) (F z.1) z.2 /
          massPowerNormalizer ν (fun ω => highRawDensityMass (p ω)) n)) := by
  let m := fun ω => highRawDensityMass (p ω)
  have hm := highRawDensityMass_joint_measurable hp
  have hbound (ω : Ω) :=
    highRawDensityMass_mem_Icc hp.of_uncurry_left haRaw
      (Filter.Eventually.of_forall (hraw ω))
  let _ := Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel
    (f := fun ω z => ENNReal.ofReal (highSampleLikelihood a V (p ω) (F ω) z))
    (Kernel.const Ω (highSampleReference d n)) (fun _ _ => ENNReal.ofReal_ne_top)
  change (ν.withDensity (fun ω => ENNReal.ofReal (m ω ^ n / massPowerNormalizer ν m n))).compProd
    ((Kernel.const Ω (highSampleReference d n)).withDensity
      (fun ω z => ENNReal.ofReal (highSampleLikelihood a V (p ω) (F ω) z))) = _
  rw [Measure.withDensity_compProd_withDensity
    (f := fun ω => ENNReal.ofReal (m ω ^ n / massPowerNormalizer ν m n))
    (g := fun ω z => ENNReal.ofReal (highSampleLikelihood a V (p ω) (F ω) z))
      (ENNReal.measurable_ofReal.comp ((hm.pow_const n).div_const _))
      (ENNReal.measurable_ofReal.comp (highSampleLikelihood_joint_measurable n a V hp hF)),
    Measure.compProd_const]
  congr 1
  funext z
  rw [← ENNReal.ofReal_mul (div_nonneg (pow_nonneg (haRaw.le.trans (hbound z.1).1) n)
    (massPowerNormalizer_pos ν hm n haRaw hbound).le)]
  congr 1
  trans (m z.1 ^ n * highSampleLikelihood a V (p z.1) (F z.1) z.2) / massPowerNormalizer ν m n
  · ring
  rw [highSampleLikelihood_mass_cancellation n a V (F z.1)
    (haRaw.trans_le (hbound z.1).1).ne']
end

section
/-!
# Genuine mass-power tilt tail from an exponential moment bound
-/

variable {Ω : Type*} [MeasurableSpace Ω]

variable (a : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] {m : Ω → ℝ} (hm : Measurable m)
  (n : ℕ) {l b : ℝ} (hl : 0 < l) (hbound : ∀ ω, l ≤ m ω ∧ m ω ≤ b)
  (hmean : ∫ ω, m ω ∂μ = 1) (ε : ℝ)
include hm hl hbound hmean

/-- The source mean-one power normalizer is at least one, by the actual tangent inequality. -/
theorem massPowerNormalizer_one_le :
    1 ≤ massPowerNormalizer μ m n := by
  have hi := massPower_integrable μ hm 1 hl hbound
  have him : Integrable m μ := by grind
  have hh : (∫ ω, 1 + (n : ℝ) * (m ω - 1) ∂μ) ≤ ∫ ω, m ω ^ n ∂μ :=
    integral_mono ((integrable_const 1).add ((him.sub (integrable_const 1)).const_mul (n : ℝ)))
      (massPower_integrable μ hm n hl hbound)
      (fun ω => one_add_mul_sub_le_pow ((by norm_num : (-1 : ℝ) ≤ 0).trans (hl.le.trans (hbound ω).1)) n)
  have he : (∫ ω, 1 + (n : ℝ) * (m ω - 1) ∂μ) = 1 := by
    refine Eq.trans
      (integral_add (integrable_const 1) ((him.sub (integrable_const 1)).const_mul (n : ℝ)))
      ?_
    rw [integral_const_mul, integral_sub him (integrable_const 1), hmean]; simp
  rw [he] at hh
  exact hh

omit hmean

/-- The true mass-power tilt of a measurable event is its normalized weighted indicator integral. -/
theorem massPowerTilt_real_apply
    {S : Set Ω} (hS : MeasurableSet S) :
    (massPowerTilt μ m n).real S =
      ∫ ω, S.indicator (fun ω => m ω ^ n / massPowerNormalizer μ m n) ω ∂μ := by
  have hG := massPowerNormalizer_pos μ hm n hl hbound
  rw [← integral_indicator_one hS, massPowerTilt,
    integral_withDensity_eq_integral_toReal_smul ((hm.pow_const n).div_const _).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  by_cases hω : ω ∈ S <;> simp [hω, ENNReal.toReal_ofReal
    (div_nonneg (pow_nonneg (hl.le.trans (hbound ω).1) _) hG.le), smul_eq_mul]

/-- A positive bounded mass has an integrable exponential at every real parameter. -/
theorem boundedMass_exp_integrable
    (u : ℝ) :
    Integrable (fun ω => Real.exp (u * (m ω - 1))) μ := by
  apply Integrable.of_bound (Real.measurable_exp.comp (measurable_const.mul (hm.sub measurable_const))).aestronglyMeasurable
    (Real.exp (|u| * (|b| + 1)))
  apply Eventually.of_forall
  intro ω
  change ‖Real.exp (u * (m ω - 1))‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.2
  have hz : |m ω - 1| ≤ |b| + 1 := by
    grind
  exact (le_abs_self _).trans (by rw [abs_mul]; gcongr)

include hmean

omit hm hl hbound hmean

include hm hl hbound hmean

/-- The source mass-power tilted exceptional tail follows from its actual mean-one MGF.
This is a probability lemma; the history MGF is established independently from finite label blocks. -/
theorem massPowerTilt_abs_tail
    {a ε : ℝ} (ha : 0 < a)
    (hmgf : ∀ u : ℝ, (∫ ω, Real.exp (u * (m ω - 1)) ∂μ) ≤ Real.exp (a * u ^ 2))
    (hε : 8 * a * (n : ℝ) ≤ ε) :
    (massPowerTilt μ m n).real {ω | ε < |m ω - 1|} ≤ 2 * Real.exp (-ε ^ 2 / (8 * a)) := by
  have he0 := (by positivity : (0 : ℝ) ≤ 8 * a * (n : ℝ)).trans hε
  have hr : (massPowerTilt μ m n).real {ω | ε < m ω - 1} ≤ Real.exp (-ε ^ 2 / (8 * a)) := by
    have hs :
        0 ≤ ε / (2 * a) - (n : ℝ) ∧
          -(ε / (2 * a) - (n : ℝ)) * ε + a * ((n : ℝ) + (ε / (2 * a) - (n : ℝ))) ^ 2 ≤
            -ε ^ 2 / (8 * a) := by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hu : 0 ≤ ε / (2 * a) - (n : ℝ) := by
        apply sub_nonneg.2
        apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * a)).2
        nlinarith
      have he : (n : ℝ) * ε ≤ ε ^ 2 / (8 * a) := by
        apply (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * a)).2
        nlinarith [mul_nonneg ((by positivity : (0 : ℝ) ≤ 8 * a * (n : ℝ)).trans hε) (sub_nonneg.2 hε)]
      have hid : -(ε / (2 * a) - (n : ℝ)) * ε + a * ((n : ℝ) + (ε / (2 * a) - (n : ℝ))) ^ 2 =
          (n : ℝ) * ε - 2 * (ε ^ 2 / (8 * a)) := by field_simp; ring
      grind
    calc
      _ ≤ Real.exp (-(ε / (2 * a) - (n : ℝ)) * ε) *
          ∫ ω, Real.exp (((n : ℝ) + (ε / (2 * a) - (n : ℝ))) * (m ω - 1)) ∂μ :=
        by
          let S := {ω | ε < m ω - 1}
          have hS : MeasurableSet S := measurableSet_lt measurable_const (hm.sub measurable_const)
          have hG := massPowerNormalizer_one_le μ hm n hl hbound hmean
          rw [massPowerTilt_real_apply μ hm n hl hbound hS, ← integral_const_mul]
          apply integral_mono (((massPower_integrable μ hm n hl hbound).div_const _).indicator hS)
            ((boundedMass_exp_integrable μ hm hl hbound ((n : ℝ) + ((ε / (2 * a)) - (↑n)))).const_mul _)
          intro ω
          by_cases hω : ω ∈ S
          · simp only [Set.indicator_of_mem hω]
            have hm0 := hl.le.trans (hbound ω).1
            have hpow : m ω ^ n ≤ Real.exp ((n : ℝ) * (m ω - 1)) := by
              have hbase : m ω ≤ Real.exp (m ω - 1) := by
                have hh := Real.add_one_le_exp (m ω - 1)
                linarith
              exact LE.le.trans_eq (pow_le_pow_left₀ hm0 hbase n) (Real.exp_nat_mul _ _).symm
            apply le_trans (div_le_self (pow_nonneg hm0 n) hG)
            apply le_trans hpow
            rw [← Real.exp_add]
            apply Real.exp_le_exp.2
            have hh : ε ≤ m ω - 1 := hω.le
            nlinarith
          · simp only [Set.indicator_of_notMem hω]
            positivity
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left (hmgf _) (Real.exp_pos _).le
      _ ≤ _ := by rw [← Real.exp_add]; bound
  have hlower : (massPowerTilt μ m n).real {ω | m ω - 1 < -ε} ≤ Real.exp (-ε ^ 2 / (8 * a)) := by
    calc
      _ ≤ Real.exp (-(ε / (2 * a)) * ε) * ∫ ω, Real.exp ((-(ε / (2 * a))) * (m ω - 1)) ∂μ :=
        by
          let u := ε / (2 * a)
          have hu : 0 ≤ u := div_nonneg he0 (by positivity)
          let S := {ω | m ω - 1 < -ε}
          have hS : MeasurableSet S := measurableSet_lt (hm.sub measurable_const) measurable_const
          have hG := massPowerNormalizer_one_le μ hm n hl hbound hmean
          rw [massPowerTilt_real_apply μ hm n hl hbound hS, ← integral_const_mul]
          apply integral_mono (((massPower_integrable μ hm n hl hbound).div_const _).indicator hS)
            ((boundedMass_exp_integrable μ hm hl hbound (-u)).const_mul _)
          intro ω
          by_cases hω : ω ∈ S
          · simp only [Set.indicator_of_mem hω]
            have hm0 := hl.le.trans (hbound ω).1
            have hm1 : m ω ≤ 1 := by grind
            apply le_trans (div_le_self (pow_nonneg hm0 n) hG)
            apply le_trans (pow_le_one₀ hm0 hm1)
            rw [← Real.exp_add]
            apply Real.one_le_exp_iff.2
            have hh : m ω - 1 ≤ -ε := hω.le
            nlinarith
          · simp only [Set.indicator_of_notMem hω]
            positivity
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left (hmgf _) (Real.exp_pos _).le
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by
          have hid : -(ε / (2 * a)) * ε + a * (-(ε / (2 * a))) ^ 2 =
              -2 * (ε ^ 2 / (8 * a)) := by field_simp; ring
          rw [hid]
          simp only [neg_div]
          have hn : 0 ≤ ε ^ 2 / (8 * a) := div_nonneg (sq_nonneg _) (by positivity)
          linarith)
  have hset : {ω | ε < |m ω - 1|} = {ω | ε < m ω - 1} ∪ {ω | m ω - 1 < -ε} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, lt_abs]
    grind
  rw [hset]
  exact (measureReal_union_le _ _).trans (by linarith)
end

end NearlyMinimax
