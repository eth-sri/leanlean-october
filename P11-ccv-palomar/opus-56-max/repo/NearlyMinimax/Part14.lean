module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part05
public import NearlyMinimax.Part06
public import NearlyMinimax.Part07
public import NearlyMinimax.Part08
public import NearlyMinimax.Part09
public import NearlyMinimax.Part11
public import NearlyMinimax.Part13
public import RoughRegime.Part01

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax
section
open RoughRegime.GeneralTesting RoughRegime.LowerMeasure
def encodeResponse (a : ℝ) :
    (Fin n → Fin 3) × (Fin n → Covariate d) → Fin n → Observation d :=
  fun z i => (z.2 i, ternaryValue a (z.1 i))

end

def responseIndexKernel [MeasurableSpace α] (a V : ℝ)
    (F : α → ℝ) (hF : Measurable F) : Kernel α (Fin 3) where
  toFun x := ∑ y : Fin 3, ENNReal.ofReal (ternaryMass a (F x) V y) • Measure.dirac y
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp
    exact Finset.measurable_sum _ fun y _ =>
      (ENNReal.measurable_ofReal.comp (ternaryMass_measurable_comp a V F hF y)).mul_const _

theorem responseIndexKernel_apply [MeasurableSpace α] (a V F hF) (x : α) :
    responseIndexKernel a V F hF x =
      ∑ y : Fin 3, ENNReal.ofReal (ternaryMass a (F x) V y) • Measure.dirac y := rfl

theorem responseIndexKernel_markov [MeasurableSpace α] (a V)
    (F : α → ℝ) (hF) (ha : a ≠ 0)
    (hp : ∀ x y, 0 ≤ ternaryMass a (F x) V y) :
    IsMarkovKernel (responseIndexKernel a V F hF) := by
  constructor
  intro x
  constructor
  simp [responseIndexKernel_apply]
  rw [← ENNReal.ofReal_sum_of_nonneg (by grind), ternary_normalized a _ V ha]
  simp

/-- The genuine conditional law of all finite response labels. -/
def responseSampleIndexKernel [MeasurableSpace α] (n) (a V : ℝ)
    (F : α → ℝ) (hF : Measurable F) : Kernel (Fin n → α) (Fin n → Fin 3) where
  toFun x := ∑ y : Fin n → Fin 3,
    ENNReal.ofReal (∏ i, ternaryMass a (F (x i)) V (y i)) • Measure.dirac y
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp
    apply Finset.measurable_sum
    intro y _
    apply Measurable.mul_const
    apply ENNReal.measurable_ofReal.comp
    exact Finset.measurable_prod _ fun i _ =>
      ternaryMass_measurable_comp a V _
        (by fun_prop) _

theorem responseSampleIndexKernel_apply [MeasurableSpace α]
    (n a V F hF) (x : Fin n → α) :
    responseSampleIndexKernel n a V F hF x =
      ∑ y : Fin n → Fin 3,
        ENNReal.ofReal (∏ i, ternaryMass a (F (x i)) V (y i)) • Measure.dirac y := rfl

theorem responseSampleIndexKernel_markov [MeasurableSpace α]
    (n a V) (F : α → ℝ) (hF) (ha : a ≠ 0)
    (hp : ∀ x y, 0 ≤ ternaryMass a (F x) V y) :
    IsMarkovKernel (responseSampleIndexKernel n a V F hF) := by
  constructor
  intro x
  constructor
  simp only [responseSampleIndexKernel_apply, Measure.finsetSum_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => Finset.prod_nonneg
      (by grind), ← Fintype.prod_sum]
  simp [ternary_normalized a _ V ha]

/-- Encode all finite response labels as the paper's real observations. -/
def encodeDesignResponse (a : ℝ) :
    (Fin n → Covariate d) × (Fin n → Fin 3) → Fin n → Observation d :=
  fun z i => (z.1 i, ternaryValue a (z.2 i))

theorem encodeDesignResponse_measurable (a) :
    Measurable (encodeDesignResponse (d := d) (n := n) a) := ((by
      apply Measurable.of_eval
      intro i
      exact ((measurable_pi_apply i).comp measurable_snd).prodMk
        (by fun_prop) : Measurable (encodeResponse (d := d) (n := n) a))).comp measurable_swap

/-- Genuine finite conditional integrals, with no density representation
assumption, equal the likelihood sums used by the score proof. -/
theorem responseSampleIndexKernel_integral [MeasurableSpace α]
    (n a V F hF) (x : Fin n → α)
    (hp : ∀ i y, 0 ≤ ternaryMass a (F (x i)) V y)
    (H : (Fin n → Fin 3) → ℝ) :
    ∫ y, H y ∂responseSampleIndexKernel n a V F hF x =
      ∑ y, (∏ i, ternaryMass a (F (x i)) V (y i)) * H y := by
  have responseSampleIndexKernel_apply : responseSampleIndexKernel n a V F hF x =
    ∑ y : Fin n → Fin 3,
      ENNReal.ofReal (∏ i, ternaryMass a (F (x i)) V (y i)) • Measure.dirac y := rfl
  rw [responseSampleIndexKernel_apply, integral_finsetSum_measure]
  · simp
    apply Finset.sum_congr rfl
    intro y _
    rw [ENNReal.toReal_ofReal (Finset.prod_nonneg (by grind))]
  · intro y _
    let _ := (Measure.dirac y).smul_finite
      (c := ENNReal.ofReal (∏ i, ternaryMass a (F (x i)) V (y i))) ENNReal.ofReal_ne_top
    fun_prop

theorem highRawDensity_integrable_of_interval (p)
    (hp : Measurable p) (a b : ℝ) (ha : 0 < a)
    (hb : ∀ᵐ x ∂cubeVolume d, a ≤ p x ∧ p x ≤ b) :
    Integrable p (cubeVolume d) := by
  let _ := cubeVolume_isProbability d
  apply (integrable_const b).mono' hp.aestronglyMeasurable
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (ha.le.trans hx.1)]
  linarith

theorem highRawDensityMass_mem_Icc (p)
    (hp : Measurable p) (a b) (ha : 0 < a)
    (hb : ∀ᵐ x ∂cubeVolume d, a ≤ p x ∧ p x ≤ b) :
    highRawDensityMass p ∈ Icc a b := by
  let _ := cubeVolume_isProbability d
  have hi := highRawDensity_integrable_of_interval p hp a b ha hb
  constructor
  · simpa [highRawDensityMass] using
      integral_mono_ae (integrable_const a) hi (hb.mono (by grind))
  · simpa [highRawDensityMass] using
      integral_mono_ae hi (integrable_const b) (hb.mono (by simp))

theorem normalizedDensityTernaryParameter_design_probability
    (p) (hp : Measurable p) (a b) (ha : 0 < a)
    (hb : ∀ᵐ x ∂cubeVolume d, a ≤ p x ∧ p x ≤ b) :
    IsProbabilityMeasure ((cubeVolume d).withDensity
      fun x => ENNReal.ofReal (highNormalizedDensity p x)) := by
  constructor
  simpa using highNormalizedDensity_normalized p (highRawDensity_integrable_of_interval p hp a b ha hb)
    (hb.mono fun x hx => ha.le.trans hx.1) (ha.trans_le (highRawDensityMass_mem_Icc p hp a b ha hb).1)

theorem normalizedDensityTernaryParameter_sample_index_map
    (p) (hdesign : IsProbabilityMeasure ((cubeVolume d).withDensity fun x => ENNReal.ofReal (highNormalizedDensity p x)))
    (n a V F hF ha hp) :
    ((Measure.pi fun _ => (cubeVolume d).withDensity fun x => ENNReal.ofReal (highNormalizedDensity p x)).compProd
      (responseSampleIndexKernel n a V F hF)).map (encodeDesignResponse a) =
      sampleLaw (normalizedDensityTernaryParameter p F a V hF ha hp) n := by
  let _ := responseIndexKernel_markov a V F hF ha hp
  have hsingle : MeasurePreserving
      (fun z : Covariate d × Fin 3 => (z.1, ternaryValue a z.2))
      _
      _ :=
    ⟨by fun_prop,
      (by
        let _ := cubeVolume_isProbability d
        let _ := hdesign
        let _ := responseIndexKernel_markov a V F hF ha hp
        let _ := ternaryErrorKernel_markov a V F hF ha hp
        have hencode : Measurable fun z : Covariate d × Fin 3 => (z.1, ternaryValue a z.2) :=
          by fun_prop
        have hreal : Measurable fun z : Covariate d × ℝ => (z.1, F z.1 + z.2) :=
          by fun_prop
        ext s hs
        rw [Measure.map_apply hencode hs]
        change _ = ((designLaw _).compProd
          _).map (fun z => (z.1, F z.1 + z.2)) s
        rw [Measure.map_apply hreal hs]
        change _ = ((cubeVolume d).withDensity _).compProd (ternaryErrorKernel a V F hF) _
        rw [Measure.compProd_apply (hs.preimage hencode), Measure.compProd_apply (hs.preimage hreal)]
        congr with x
        simp only [responseIndexKernel_apply, ternaryErrorKernel_apply, Measure.finsetSum_apply, Measure.smul_apply]
        congr! with y
        by_cases h : (x, ternaryValue a y) ∈ s <;> simp [h] : (((cubeVolume d).withDensity fun x => ENNReal.ofReal (highNormalizedDensity p x)).compProd (responseIndexKernel a V F hF)).map
        (fun z => (z.1, ternaryValue a z.2)) =
        observationLaw (normalizedDensityTernaryParameter p F a V hF ha hp))⟩
  let _ : IsProbabilityMeasure (observationLaw _) := by
    rw [← hsingle.map_eq]
    infer_instance
  have h := (measurePreserving_pi _ _ fun _ : Fin n => hsingle).map_eq
  rw [← (by
    let _ := responseIndexKernel_markov a V F hF ha hp
    let _ := responseSampleIndexKernel_markov n a V F hF ha hp
    have hm : Measurable fun z : (Fin n → (Covariate d)) × (Fin n → Fin 3) =>
        fun i => (z.1 i, z.2 i) := by fun_prop
    symm
    apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),
      Measure.compProd_apply ((MeasurableSet.univ_pi hs).preimage hm)]
    have hinner x' :
        responseSampleIndexKernel n a V F hF x'
          (Prod.mk x' ⁻¹' (fun z =>
            fun i => (z.1 i, z.2 i)) ⁻¹' Set.pi Set.univ s) =
          ∏ i, ∑ y : Fin 3, ENNReal.ofReal (ternaryMass a (F (x' i)) V y) *
            (s i).indicator 1 (x' i, y) := by
      simp only [responseSampleIndexKernel_apply, Measure.finsetSum_apply, Measure.smul_apply]
      simp_rw [ENNReal.ofReal_prod_of_nonneg fun i _ => hp _ _]
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : ∀ i, (x' i, y i) ∈ s i
      · simp_all
      · obtain ⟨i, hi⟩ := not_forall.mp h
        rw [Finset.prod_mul_distrib]
        have hzero : ∏ j, (s j).indicator (1 : (Covariate d) × Fin 3 → ℝ≥0∞) (x' j, y j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
        simp_all
    simp_rw [hinner]
    let G := fun i x' =>
      ∑ y : Fin 3, ENNReal.ofReal (ternaryMass a (F x') V y) * (s i).indicator 1 (x', y)
    have hG : ∀ i, Measurable (G i) := by
      intro i
      exact Finset.measurable_sum _ fun y _ =>
        (ENNReal.measurable_ofReal.comp (ternaryMass_measurable_comp a V F hF y)).mul
          ((Measurable.indicator measurable_const (hs i)).comp (measurable_id.prodMk measurable_const))
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _
      (iIndepFun_pi fun i => (hG i).aemeasurable)
      (by fun_prop)]
    apply Finset.prod_congr rfl
    intro i _
    rw [(measurePreserving_eval _ i).lintegral_comp (hG i), Measure.compProd_apply (hs i)]
    apply lintegral_congr
    intro x'
    simp [G, responseIndexKernel_apply]
    rfl : ((Measure.pi fun _ : Fin n => ((cubeVolume d).withDensity fun x => ENNReal.ofReal (highNormalizedDensity p x))).compProd
    (responseSampleIndexKernel n a V F hF)).map
    (fun z : (Fin n → (Covariate d)) × (Fin n → Fin 3) => fun i => (z.1 i, z.2 i)) =
    Measure.pi fun _ => ((cubeVolume d).withDensity fun x => ENNReal.ofReal (highNormalizedDensity p x)).compProd (responseIndexKernel a V F hF)),
    Measure.map_map] at h
  · exact h
  all_goals fun_prop

/-- Density tensorization for a finite iid product, proved on measurable boxes. -/
theorem probability_pi_withDensity [MeasurableSpace α]
    (μ) [IsProbabilityMeasure μ] (f : α → ℝ≥0∞) (hf : Measurable f)
    (hprob : IsProbabilityMeasure (μ.withDensity f)) (n) :
    Measure.pi (fun _ : Fin n => μ.withDensity f) =
      (Measure.pi fun _ => μ).withDensity fun x => ∏ i, f (x i) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator]
  · have he x :
        (Set.pi Set.univ s).indicator (fun x => ∏ i, f (x i)) x =
          ∏ i, (s i).indicator f (x i) := by
      by_cases h : ∀ i, x i ∈ s i
      · simp_all
      · obtain ⟨i, hi⟩ := not_forall.mp h
        have hz : ∏ j, (s j).indicator f (x j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp_all)
        simp_all
    simp_rw [he]
    let G := fun i => (s i).indicator f
    have hG : ∀ i, Measurable (G i) := fun i => hf.indicator (hs i)
    change ∫⁻ x, ∏ i, G i _ ∂Measure.pi _ = _
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _
      (iIndepFun_pi (by fun_prop))
      (by fun_prop)]
    congr! with i
    rw [(measurePreserving_eval _ i).lintegral_comp (hG i)]
    change ∫⁻ b, (s i).indicator f b ∂μ = _
    simp_all
  · exact MeasurableSet.univ_pi hs

def highSampleLikelihood (n a V)
    (p F : Covariate d → ℝ) (z : (Fin n → Covariate d) × (Fin n → Fin 3)) :=
  (∏ i, p (z.1 i)) / highRawDensityMass p ^ n *
    ∏ i, ternaryMass a (F (z.1 i)) V (z.2 i)

/-- Exact iid sample density with the raw mass raised to the sample size. -/
theorem highSample_index_density (n p F)
    (hp : Measurable p) (hF a V)
    (hdesign : IsProbabilityMeasure ((cubeVolume d).withDensity
      fun x => ENNReal.ofReal (highNormalizedDensity p x)))
    (hraw : ∀ x, 0 ≤ p x) (hm : 0 < highRawDensityMass p)
    (hq0 : ∀ x y, 0 ≤ ternaryMass a (F x) V y) :
    (Measure.pi fun _ => (cubeVolume d).withDensity
      fun x => ENNReal.ofReal (highNormalizedDensity p x)).compProd
      (responseSampleIndexKernel n a V F hF) =
    ((Measure.pi fun _ => cubeVolume d).prod
      Measure.count).withDensity
        fun z => ENNReal.ofReal (highSampleLikelihood n a V p F z) := by
  let _ := cubeVolume_isProbability d
  have hf : Measurable fun x => ENNReal.ofReal _ :=
    ENNReal.measurable_ofReal.comp (highNormalizedDensity_measurable p hp)
  let _ := Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel
    (f := fun x y => ENNReal.ofReal (∏ i, ternaryMass a (F (x i)) V (y i)))
    (Kernel.const (Fin n → Covariate d) (Measure.count : Measure (Fin n → Fin 3)))
    fun _ _ => ENNReal.ofReal_ne_top
  rw [probability_pi_withDensity _ _ hf hdesign n,
    (by
      ext x : 1
      rw [Kernel.withDensity_apply _ (by
        apply measurable_from_prod_countable_left
        intro y
        apply ENNReal.measurable_ofReal.comp
        exact Finset.measurable_prod _ fun i _ =>
          ternaryMass_measurable_comp a V _
            (by fun_prop) _)]
      simp [count_withDensity, responseSampleIndexKernel_apply] : responseSampleIndexKernel n a V F hF =
      (Kernel.const (Fin n → (Covariate d)) Measure.count).withDensity
        fun x y => ENNReal.ofReal (∏ i, ternaryMass a (F (x i)) V (y i))),
    Measure.withDensity_compProd_withDensity
      (f := fun x : Fin n → Covariate d => ∏ i, ENNReal.ofReal _)
      (Finset.measurable_prod _ fun i _ => hf.comp (measurable_pi_apply i)) (by
    apply measurable_from_prod_countable_left
    intro y
    apply ENNReal.measurable_ofReal.comp
    exact Finset.measurable_prod _ fun i _ =>
      ternaryMass_measurable_comp a V _
        (by fun_prop) _),
    Measure.compProd_const]
  congr 1
  funext z
  have hpn i : 0 ≤ highNormalizedDensity p (z.1 i) :=
    div_nonneg (by grind) hm.le
  rw [← ENNReal.ofReal_prod_of_nonneg (by grind),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg (by grind))]
  simp [highSampleLikelihood, highNormalizedDensity]

section Packet
variable {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] [DecidableEq ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

variable (σ : Measure Z) [IsFiniteMeasure σ] (a b : ℝ) (m r D q : ℕ) (C δ : ℝ)
  (A : Z → ι → ι → ℝ) (hA : ∀ i j, Measurable (fun ζ => A ζ i j))
  (hcost : Integrable (separatedMatrixCost A) σ)
  (hpos : 0 < highPacketMarkMass σ a b m r D q C A)

include hA hcost hpos

end Packet

def highCenterResolutionThreshold (C : ModelConstants d) :=
  max 2 (highCenterRadius C)⁻¹

theorem highCenterResolution_guards (C : ModelConstants d) (M)
    (hM : highCenterResolutionThreshold C ≤ M) : 2 ≤ M ∧ 1 / M ≤ highCenterRadius C := by
  have hM2 := (le_max_left _ _).trans hM
  use hM2
  apply (div_le_iff₀ (by linarith)).mpr
  have hh := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hM) (highCenterRadius_pos C).le
  rw [mul_inv_cancel₀ (highCenterRadius_pos C).ne'] at hh
  nlinarith

section
attribute [local instance] Classical.propDecidable
section
variable {J : Type*} [Fintype J] {E : J → Type*} [∀ j, MeasurableSpace (E j)]

theorem rowSigmaMk_measurable (j) : Measurable (@Sigma.mk J E j) := by
  apply Measurable.of_le_map
  exact iInf_le _ j

theorem rowSigmaFunction_measurable (F : (j : J) → E j → ℝ)
    (hF : ∀ j, Measurable (F j)) : Measurable fun e : Sigma E => F e.1 e.2 := by
  intro s hs
  measurability

def highRowTotalMass (B : J → ℝ) := ∑ j, B j

def highRowSelectionProbability (B) (j : J) := B j / highRowTotalMass B

theorem highRowSelectionProbability_sum (B : J → ℝ) (hTotal : highRowTotalMass B ≠ 0) :
    ∑ j, highRowSelectionProbability B j = 1 := by
  unfold highRowSelectionProbability
  rw [← Finset.sum_div]
  exact div_self hTotal

/-- The actual positive reference law on the finite tagged mark union. -/
def highRowReferenceUnion (π : (j : J) → Measure (E j)) (B : J → ℝ) : Measure (Sigma E) :=
  ∑ j, ENNReal.ofReal (highRowSelectionProbability B j) • (π j).map (Sigma.mk j)

theorem highRowSelectionProbability_nonneg (B) (hB : ∀ j, 0 ≤ B j) (j : J) :
    0 ≤ highRowSelectionProbability B j :=
  div_nonneg (hB j) (Finset.sum_nonneg (by grind))

theorem highRowReferenceUnion_probability (π : (j : J) → Measure (E j))
    [∀ j, IsProbabilityMeasure (π j)] (B) (hB : ∀ j, 0 ≤ B j)
    (hTotal : 0 < highRowTotalMass B) : IsProbabilityMeasure (highRowReferenceUnion π B) := by
  constructor
  rw [highRowReferenceUnion, Measure.finsetSum_apply]
  simp
  rw [← ENNReal.ofReal_sum_of_nonneg (by grind [highRowSelectionProbability_nonneg]),
    highRowSelectionProbability_sum B hTotal.ne']
  norm_num

theorem highRowReferenceUnion_integrable (π B)
    (F : Sigma E → ℝ) (hF : Measurable F)
    (hInt : ∀ j, Integrable (fun e => F ⟨j, e⟩) (π j)) :
    Integrable F (highRowReferenceUnion π B) := by
  apply integrable_finsetSum_measure.mpr
  intro j _
  exact ((integrable_map_measure hF.aestronglyMeasurable (rowSigmaMk_measurable j).aemeasurable).mpr
    (hInt j)).smul_measure ENNReal.ofReal_ne_top

theorem highRowReferenceUnion_integral (π B)
    (hB : ∀ j, 0 ≤ B j) (F : Sigma E → ℝ) (hF : Measurable F)
    (hInt : ∀ j, Integrable (fun e => F ⟨j, e⟩) (π j)) :
    ∫ e, F e ∂highRowReferenceUnion π B =
      ∑ j, highRowSelectionProbability B j * ∫ e, F ⟨j, e⟩ ∂π j := by
  unfold highRowReferenceUnion
  rw [integral_finsetSum_measure fun j _ =>
    ((integrable_map_measure hF.aestronglyMeasurable (rowSigmaMk_measurable j).aemeasurable).mpr
      (hInt j)).smul_measure ENNReal.ofReal_ne_top]
  congr! with j
  have highRowSelectionProbability_nonneg : 0 ≤ highRowSelectionProbability B j := div_nonneg (hB j) (Finset.sum_nonneg (by grind))
  rw [integral_smul_measure, integral_map (rowSigmaMk_measurable j).aemeasurable hF.aestronglyMeasurable,
    ENNReal.toReal_ofReal (highRowSelectionProbability_nonneg), smul_eq_mul]

def highRowUnionActivation (B) (w : (j : J) → E j → ℝ) (e : Sigma E) :=
  w e.1 e.2 / highRowSelectionProbability B e.1

theorem highRowUnionActivation_measurable (B) (w : (j : J) → E j → ℝ)
    (hw : ∀ j, Measurable (w j)) : Measurable (highRowUnionActivation B w) :=
  rowSigmaFunction_measurable _ fun j => (hw j).div_const _

theorem highRowUnionActivation_integrable (π B) (w : (j : J) → E j → ℝ) (hw : ∀ j, Measurable (w j))
    (hInt : ∀ j, Integrable (w j) (π j)) :
    Integrable (highRowUnionActivation B w) (highRowReferenceUnion π B) :=
  highRowReferenceUnion_integrable π B _ (highRowUnionActivation_measurable B w hw)
    fun j => by simpa [highRowUnionActivation] using
      (by fun_prop)

theorem highRowSelectionProbability_pos (B) (hB : ∀ j, 0 < B j)
    (hTotal : 0 < highRowTotalMass B) (j : J) : 0 < highRowSelectionProbability B j :=
  div_pos (hB j) hTotal

/-- The signed action of all row tags is exactly the sum of their genuine
row actions; the mixture weights cancel and no signed action premise is used. -/
theorem highRowUnionActivation_action (π B) (hB : ∀ j, 0 < B j) (hTotal : 0 < highRowTotalMass B)
    (w) (hw : ∀ j, Measurable (w j))
    (F : Sigma E → ℝ) (hF : Measurable F)
    (hInt : ∀ j, Integrable (fun e => w j e * F ⟨j, e⟩) (π j)) :
    ∫ e, highRowUnionActivation B w e * F e ∂highRowReferenceUnion π B =
      ∑ j, ∫ e, w j e * F ⟨j, e⟩ ∂π j := by
  have he j : (fun e => highRowUnionActivation B w ⟨j,e⟩ * F ⟨j,e⟩) =
      fun e => w j e * F ⟨j,e⟩ / highRowSelectionProbability B j := by
    funext e
    unfold highRowUnionActivation
    ring
  rw [highRowReferenceUnion_integral π B (by grind)
    (fun e => highRowUnionActivation B w e * F e)
    ((highRowUnionActivation_measurable B w hw).mul hF)
    fun j => by rw [he j]; fun_prop]
  congr! with j
  rw [he j, integral_div]
  grind [highRowSelectionProbability_pos]

theorem highRowReferenceUnion_integral_common_mean (π B) (hB : ∀ j, 0 ≤ B j) (hTotal : 0 < highRowTotalMass B)
    (F : (j : J) → E j → ℝ) (hF : ∀ j, Measurable (F j))
    (hInt : ∀ j, Integrable (F j) (π j)) (m)
    (hMean : ∀ j, ∫ e, F j e ∂π j = m) :
    ∫ e : Sigma E, F e.1 e.2 ∂highRowReferenceUnion π B = m := by
  rw [highRowReferenceUnion_integral π B hB _ (rowSigmaFunction_measurable F hF) hInt]
  simp [hMean]
  rw [← Finset.sum_mul, highRowSelectionProbability_sum B hTotal.ne', one_mul]

end

section
variable {J : Type*} [Fintype J] {E : J → Type*} [∀ j, MeasurableSpace (E j)]

def highCenteredRowUnionLaw (π : (j : J) → Measure (E j)) (B : J → ℝ) (δ : ℝ) :
    Measure (Sigma E ⊕ Unit) := balancedReferenceLaw (highRowReferenceUnion π B) δ

def highCenteredRowUnionActivation (B : J → ℝ) (w : (j : J) → E j → ℝ) (δ : ℝ) :
    Sigma E ⊕ Unit → ℝ := balancedActivation (highRowUnionActivation B w) δ

def highCenteredRowUnionIntercept (π : (j : J) → Measure (E j)) (B : J → ℝ)
    (intercept : (j : J) → E j → ℝ) (δ : ℝ) : Sigma E ⊕ Unit → ℝ :=
  balancedIntercept (fun e => intercept e.1 e.2) δ
    (∫ e : Sigma E, intercept e.1 e.2 ∂highRowReferenceUnion π B)

def highCenteredRowUnionSlope (slope : (j : J) → E j → ℝ) : Sigma E ⊕ Unit → ℝ :=
  balancedSlope fun e => slope e.1 e.2

theorem highCenteredRowUnionLaw_probability (π : (j : J) → Measure (E j))
    [∀ j, IsProbabilityMeasure (π j)] (B) (hB : ∀ j, 0 ≤ B j)
    (hTotal : 0 < highRowTotalMass B) (δ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IsProbabilityMeasure (highCenteredRowUnionLaw π B δ) := by
  letI := highRowReferenceUnion_probability π B hB hTotal
  have balancedReferenceLaw_probability : IsProbabilityMeasure (balancedReferenceLaw (highRowReferenceUnion π B) δ) := by
    constructor
    rw [balancedReferenceLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
    simp
    rw [← ENNReal.ofReal_add hδ0 (sub_nonneg.mpr hδ1)]
    simp
  exact balancedReferenceLaw_probability

theorem highCenteredRowUnionActivation_centered (π B) (hB : ∀ j, 0 ≤ B j) (w : (j : J) → E j → ℝ)
    (hw : ∀ j, Measurable (w j)) (hInt : ∀ j, Integrable (w j) (π j))
    (hCenter : ∀ j, ∫ e, w j e ∂π j = 0)
    (δ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ e, highCenteredRowUnionActivation B w δ e ∂highCenteredRowUnionLaw π B δ = 0 :=
  balancedActivation_integral_zero _ δ hδ hδ1 _ (highRowUnionActivation_measurable B w hw)
    (highRowUnionActivation_integrable π B w hw hInt)
    ((by
      rw [highRowReferenceUnion_integral π B hB _ (highRowUnionActivation_measurable B w hw)
        fun j => by simpa [highRowUnionActivation] using
          (by fun_prop)]
      simp [highRowUnionActivation, integral_div, hCenter]))

theorem highCenteredRowUnionActivation_bound (B) (hB : ∀ j, 0 < B j)
    (hTotal : 0 < highRowTotalMass B) (w)
    (hw : ∀ j e, |w j e| ≤ B j) (δ) (hδ : 0 < δ) (e : Sigma E ⊕ Unit) :
    |highCenteredRowUnionActivation B w δ e| ≤ highRowTotalMass B / δ := by
  have balancedActivation_bound (hW : ∀ e, |(highRowUnionActivation B w) e| ≤ (highRowTotalMass B)) : |balancedActivation (highRowUnionActivation B w) δ e| ≤ (highRowTotalMass B) / δ := by
    cases e with
    | inl e =>
      change |(highRowUnionActivation B w) e / δ| ≤ _
      rw [abs_div, abs_of_pos hδ]
      exact div_le_div_of_nonneg_right (hW e) hδ.le
    | inr e =>
      change |0| ≤ _
      simpa using div_nonneg hTotal.le hδ.le
  apply balancedActivation_bound
  intro e
  simpa using (by
    have hα : 0 < highRowSelectionProbability B e.1 := div_pos (hB e.1) hTotal
    unfold highRowUnionActivation
    rw [abs_div, abs_of_pos hα]
    apply (div_le_iff₀ hα).mpr
    have he : highRowTotalMass B / 1 * highRowSelectionProbability B e.1 = B e.1 / 1 := by
      unfold highRowSelectionProbability
      field_simp
    grind)

theorem highCenteredRowUnionSlope_integral_zero (π B) (hB : ∀ j, 0 ≤ B j) (hTotal : 0 < highRowTotalMass B)
    (slope : (j : J) → E j → ℝ) (hSlope : ∀ j, Measurable (slope j))
    (hiSlope : ∀ j, Integrable (slope j) (π j))
    (hCenter : ∀ j, ∫ e, slope j e ∂π j = 0)
    (δ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∫ e, highCenteredRowUnionSlope slope e ∂highCenteredRowUnionLaw π B δ = 0 :=
  balancedSlope_integral_zero _ δ hδ0 hδ1 _ (rowSigmaFunction_measurable slope hSlope)
    (highRowReferenceUnion_integrable π B _ (rowSigmaFunction_measurable slope hSlope) hiSlope)
    (highRowReferenceUnion_integral_common_mean π B hB hTotal slope hSlope hiSlope 0 hCenter)

theorem highCenteredRowUnionIntercept_integral_one (π)
    [∀ j, IsProbabilityMeasure (π j)] (B) (hB : ∀ j, 0 ≤ B j)
    (hTotal : 0 < highRowTotalMass B)
    (intercept : (j : J) → E j → ℝ) (hIntercept : ∀ j, Measurable (intercept j))
    (a b) (hBound : ∀ j e, intercept j e ∈ Icc a b)
    (δ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ∫ e, highCenteredRowUnionIntercept π B intercept δ e ∂highCenteredRowUnionLaw π B δ = 1 := by
  letI := highRowReferenceUnion_probability π B hB hTotal
  exact balancedIntercept_integral_one _ δ hδ0 hδ1 _
    (rowSigmaFunction_measurable intercept hIntercept)
    (boundedIntercept_integrable _ _
      (rowSigmaFunction_measurable intercept hIntercept) a b (by tauto))

/-- The source's single corrective intercept is legal at its uniform
resolution threshold, for the actual total union intercept mean. -/
theorem highCenteredRowUnionIntercept_source_interval (C : ModelConstants d)
    (π) [∀ j, IsProbabilityMeasure (π j)]
    (B) (hB : ∀ j, 0 ≤ B j) (hTotal : 0 < highRowTotalMass B)
    (intercept : (j : J) → E j → ℝ) (hIntercept : ∀ j, Measurable (intercept j))
    (M) (hM : highCenterResolutionThreshold C ≤ M)
    (hBound : ∀ j e, intercept j e ∈ Icc (C.densityLower+1/M) (C.densityUpper-1/M)) :
    ∀ e, highCenteredRowUnionIntercept π B intercept (highCenterMix C) e ∈
      Icc (C.densityLower+1/M) (C.densityUpper-1/M) := by
  letI := highRowReferenceUnion_probability π B hB hTotal
  have hg := highCenterResolution_guards C M hM
  intro e
  cases e with
  | inl e => tauto
  | inr u =>
    exact sourceBalancedResetAnchor_mem C M _ (by linarith) hg.2 (boundedIntercept_mean_mem (highRowReferenceUnion π B)
    _ (rowSigmaFunction_measurable intercept hIntercept)
    _ _ (by tauto))

/-- Source global density reset legality, including the one corrective branch. -/
theorem highCenteredRowUnion_reset_source_legal (C : ModelConstants d)
    (π) [∀ j, IsProbabilityMeasure (π j)]
    (B) (hB : ∀ j, 0 ≤ B j) (hTotal : 0 < highRowTotalMass B)
    (slope intercept) (hIntercept : ∀ j, Measurable (intercept j))
    (M) (hM : highCenterResolutionThreshold C ≤ M)
    (hBound : ∀ j e, intercept j e ∈ Icc (C.densityLower+1/M) (C.densityUpper-1/M))
    (hlegal : ∀ j e p, p ∈ Icc (C.densityLower+1/M) (C.densityUpper-1/M) →
      slope j e*p+intercept j e ∈ Icc (C.densityLower+1/M) (C.densityUpper-1/M))
    (e : Sigma E ⊕ Unit) (p)
    (hp : p ∈ Icc (C.densityLower+1/M) (C.densityUpper-1/M)) :
    highCenteredRowUnionSlope slope e*p+highCenteredRowUnionIntercept π B intercept (highCenterMix C) e ∈
      Icc (C.densityLower+1/M) (C.densityUpper-1/M) := by
  cases e with
  | inl e => tauto
  | inr u =>
    simpa only [highCenteredRowUnionSlope, balancedSlope]
      using by grind [highCenteredRowUnionIntercept_source_interval]

end

section
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E]

def highMarkedResponseAction (π) (activation : E → ℝ)
    (a V η) (pReset : E → Fin n → ℝ) (cReset : E → ι → ℝ)
    (g w φ) (y : Fin n → Fin 3) :=
  ∫ e, activation e * (∏ i, pReset e i) *
    highResponseProduct a V η g w φ (cReset e) y ∂π

def highMarkedLocalScore (π activation a V η) (p : Fin n → ℝ) (pReset)
    (cReset : E → ι → ℝ) (g w φ c) (y : Fin n → Fin 3) :=
  (highMarkedResponseAction π activation a V η pReset cReset g w φ y -
    η ^ 2 * (∏ i, p i) * ∑ i, w i ^ 2 * highResponseVarianceTerm a V η g w φ c y i) /
    ((∏ i, p i) * highResponseProduct a V η g w φ c y)

theorem highMarkedResponseProduct_measurable (a V η)
    (cReset : E → ι → ℝ) (hc : ∀ γ, Measurable fun e => cReset e γ)
    (g w φ) (y : Fin n → Fin 3) :
    Measurable fun e => highResponseProduct a V η g w φ (cReset e) y := by
  apply Finset.measurable_fun_prod
  intro i _
  apply ternaryMass_measurable_comp
  unfold coefficientRegression
  fun_prop

theorem highMarkedResponseProduct_abs_le_one (a V η) (ha : a ≠ 0)
    (g w φ) (v : ι → ℝ)
    (hp : ∀ i b, 0 ≤ ternaryMass a (coefficientRegression η g w φ v i) V b)
    (y : Fin n → Fin 3) : |highResponseProduct a V η g w φ v y| ≤ 1 := by
  unfold highResponseProduct
  rw [Finset.abs_prod]
  apply Finset.prod_le_one₀
  · simp
  · intro i _
    rw [abs_of_nonneg (by grind)]
    exact ternary_mass_le_one a _ V ha (hp i) _

/-- The full marked score is conditionally centered whenever the actual
signed density action vanishes. For the source row union this primitive
comes from each row's proved conditional zero-mass rule. -/
theorem highMarkedLocalScore_centered (π activation a V η ha p pReset)
    (cReset : E → ι → ℝ) (g w) (φ : Fin n → ι → ℝ) (c)
    (hpd : ∀ i, p i ≠ 0)
    (hp : ∀ i b, 0 < ternaryMass a _ V b)
    (hInt : ∀ y, Integrable (fun e => activation e * (∏ i, pReset e i) *
      highResponseProduct a V η g w φ (cReset e) y) π)
    (hDensity : ∫ e, activation e * ∏ i, pReset e i ∂π = 0) :
    ∫ y, highMarkedLocalScore π activation a V η p pReset cReset g w φ c y
      ∂Measure.pi (fun i => ternaryIndexMeasure a (coefficientRegression η g w φ c i) V
        ha fun b => (hp i b).le) = 0 := by
  rw [ternary_index_product_integral]
  change ∑ y, highResponseProduct a V η g w φ c y *
    highMarkedLocalScore π activation a V η p pReset cReset g w φ c y = 0
  have he y :
      highResponseProduct a V η g w φ c y *
        highMarkedLocalScore π activation a V η p pReset cReset g w φ c y =
      (highMarkedResponseAction π activation a V η pReset cReset g w φ y -
        η ^ 2 * (∏ i, p i) * ∑ i, w i ^ 2 *
          highResponseVarianceTerm a V η g w φ c y i) / ∏ i, p i := by
    have hL : highResponseProduct a V η g w φ c y ≠ 0 :=
      ne_of_gt (Finset.prod_pos (by grind))
    unfold highMarkedLocalScore
    grind
  simp_rw [he]
  rw [← Finset.sum_div, Finset.sum_sub_distrib,
    (by
      unfold highMarkedResponseAction
      rw [← integral_finsetSum Finset.univ (by fun_prop)]
      simp_rw [← Finset.mul_sum, high_response_product_normalized a V η ha, mul_one] : ∑ y : Fin n → Fin 3, highMarkedResponseAction π activation a V η pReset cReset g w φ y =
      ∫ e, activation e * ∏ i, pReset e i ∂π),
    hDensity, ← Finset.mul_sum, Finset.sum_comm]
  simp [← Finset.mul_sum, high_response_variance_term_sum_zero]

theorem highMarkedLocalScore_depends_on_support (π activation a V η p pReset)
    (cReset : E → ι → ℝ) (g w φ c)
    (S : Finset _) (hw : ∀ i, i ∉ S → w i = 0)
    (y y' : Fin n → Fin 3) (hyy : ∀ i ∈ S, y i = y' i)
    (hpd : ∀ i, p i ≠ 0)
    (hp : ∀ i b, 0 < ternaryMass a (coefficientRegression η g w φ c i) V b) :
    highMarkedLocalScore π activation a V η p pReset cReset g w φ c y =
      highMarkedLocalScore π activation a V η p pReset cReset g w φ c y' := by
  have hfirst : highMarkedResponseAction π activation a V η pReset cReset g w φ y /
      highResponseProduct a V η g w φ c y =
    highMarkedResponseAction π activation a V η pReset cReset g w φ y' /
      highResponseProduct a V η g w φ c y' := by
    unfold highMarkedResponseAction
    rw [← integral_div, ← integral_div]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro e
    simp only [mul_div_assoc]
    rw [(by
      let outside (z : Fin n → Fin 3) :=
        ∏ i ∈ Finset.univ \ S, ternaryMass a (g i) V (z i)
      let inside (z : Fin n → Fin 3) u :=
        ∏ i ∈ S, ternaryMass a (coefficientRegression η g w φ u i) V (z i)
      have hfactor z u :
          highResponseProduct a V η g w φ u z = outside z * inside z u := by
        unfold highResponseProduct
        rw [← Finset.prod_sdiff (Finset.subset_univ S)]
        congr 1
        apply Finset.prod_congr rfl
        grind [coefficientRegression]
      have hout z : outside z ≠ 0 := by
        apply ne_of_gt
        apply Finset.prod_pos
        intro i hi
        simpa [coefficientRegression, hw i (by grind)] using hp i _
      have hs u : inside y u = inside y' u := by
        apply Finset.prod_congr rfl
        grind
      rw [hfactor y (cReset e), hfactor y c, hfactor y' (cReset e), hfactor y' c, hs (cReset e), hs c]
      field_simp [hout y, hout y'] : highResponseProduct a V η g w φ (cReset e) y / highResponseProduct a V η g w φ c y =
      highResponseProduct a V η g w φ (cReset e) y' / highResponseProduct a V η g w φ c y')]
  have hvar :
      (∑ i, w i ^ 2 * highResponseVarianceTerm a V η g w φ c y i) /
        highResponseProduct a V η g w φ c y =
      (∑ i, w i ^ 2 * highResponseVarianceTerm a V η g w φ c y' i) /
        highResponseProduct a V η g w φ c y' := by
    simp_rw [Finset.sum_div, mul_div_assoc,
      high_response_variance_ratio a V η g w φ c y _ (by grind),
      high_response_variance_ratio a V η g w φ c y' _ (by grind)]
    congr with i
    by_cases hi : i ∈ S
    all_goals grind
  grind [highMarkedLocalScore]

end

section RowUnion
variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
  {E : J → Type*} [∀ j, MeasurableSpace (E j)]

end RowUnion

section GenericFamily
variable {J ι E : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E]

theorem highMarkedLocalScores_orthogonal
    (π : J → Measure E) (activation : J → E → ℝ) (a V η ha p) (pReset : J → E → Fin n → ℝ)
    (cReset : J → E → ι → ℝ) (g w : J → Fin n → ℝ)
    (φ : J → Fin n → ι → ℝ) (c : J → ι → ℝ) (f)
    (hreg : ∀ j, coefficientRegression η (g j) (w j) (φ j) (c j) = f)
    (S : J → Finset _) (hw : ∀ j i, i ∉ S j → w j i = 0)
    (hpd : ∀ i, p i ≠ 0) (hp : ∀ i b, 0 < ternaryMass a _ V b)
    (hInt : ∀ j y, Integrable (fun e => activation j e * (∏ i, pReset j e i) *
      highResponseProduct a V η (g j) (w j) (φ j) (cReset j e) y) (π j))
    (hDensity : ∀ j, ∫ e, activation j e * ∏ i, pReset j e i ∂π j = 0)
    (j l) (hST : Disjoint (S j) (S l)) :
    ∫ y, highMarkedLocalScore (π j) (activation j) a V η p (pReset j) (cReset j)
      (g j) (w j) (φ j) (c j) y *
      highMarkedLocalScore (π l) (activation l) a V η p (pReset l) (cReset l)
        (g l) (w l) (φ l) (c l) y
      ∂Measure.pi (fun i => ternaryIndexMeasure a (f i) V ha fun b => (hp i b).le) = 0 := by
  have hp' j i b :
      0 < ternaryMass a (coefficientRegression η (g j) (w j) (φ j) (c j) i) V b := by
    simp_all
  apply local_response_scores_orthogonal (fun i =>
    ternaryIndexMeasure a _ V ha fun b => (hp i b).le) _ _ _ _ hST
  · intro y y' hyy
    exact highMarkedLocalScore_depends_on_support _ _ a V η p
      _ _ _ _ _ _ _ (hw j) y y' hyy hpd (hp' j)
  · intro y y' hyy
    exact highMarkedLocalScore_depends_on_support _ _ a V η p
      _ _ _ _ _ _ _ (hw l) y y' hyy hpd (hp' l)
  · simpa [hreg j] using highMarkedLocalScore_centered _ _ a V η ha p
      _ _ _ _ _ _ hpd (hp' j) (hInt j) (hDensity j)

end GenericFamily

section ActualField
variable {E : Type*} [MeasurableSpace E]

def highFrameMarkedScore (d k D n) [NeZero k]
    (π : HighWindowLabels d k → Measure E)
    (activation : HighWindowLabels d k → E → ℝ) (a V η p)
    (pReset : HighWindowLabels d k → E → Fin n → ℝ)
    (cReset : HighWindowLabels d k → E → HighFrameIndex d D → ℝ)
    (c) (x : Fin n → Covariate d)
    (j y) :=
  highMarkedLocalScore (π j) (activation j) a V η p (pReset j) (cReset j)
    (fun i => highLocalFieldWithout d k D η c j (x i))
    (fun i => highPeriodicTensor d k j (x i))
    (fun i => highLocalFrameFeature k j (x i)) (c j) y

/-- Conditional orthogonality of the true complete signed-generator scores
is proved from actual response normalization, conditional density zero mass,
and the original window supports. -/
theorem highFrameMarkedScore_orthogonal (d k D n) [NeZero k] (hk : 4 ≤ k)
    (π activation) (hAct : ∀ j, Integrable (activation j) (π j))
    (a V η pPlus ha) (hpPlus : 0 ≤ pPlus) (p pReset)
    (hReset : ∀ j i, Measurable fun e => pReset j e i)
    (hBound : ∀ j e i, |pReset j e i| ≤ pPlus)
    (cReset : HighWindowLabels d k → E → HighFrameIndex d D → ℝ)
    (hcReset : ∀ j γ, Measurable fun e => cReset j e γ)
    (c) (x : Fin n → Covariate d)
    (hpd : ∀ i, p i ≠ 0)
    (hp : ∀ i b, 0 < ternaryMass a
      _ V b)
    (hpReset : ∀ j e i b, 0 ≤ ternaryMass a
      (coefficientRegression η (fun i => highLocalFieldWithout d k D η c j (x i))
        (fun i => highPeriodicTensor d k j (x i))
        (fun i => highLocalFrameFeature k j (x i)) (cReset j e) i) V b)
    (hDensity : ∀ j, ∫ e, activation j e * ∏ i, pReset j e i ∂π j = 0)
    (j l) (hjl : l ∉ highNeighborLabels d k j) :
    ∫ y, highFrameMarkedScore d k D n π activation a V η p pReset cReset c x j y *
      highFrameMarkedScore d k D n π activation a V η p pReset cReset c x l y
      ∂Measure.pi (fun i => ternaryIndexMeasure a
        (highFrameField d k η (fun l => highFramePolynomial (c l)) (x i)) V
        ha fun b => (hp i b).le) = 0 := highMarkedLocalScores_orthogonal π activation a V η ha p pReset cReset
    _
    _
    _ c
    _
    (fun j => highFrameField_coefficientRegression d k D n hk η c j x)
    _
    (fun j i hi => highPeriodicTensor_sample_zero_outside_patch d k n j x i hi)
    hpd hp (fun j y => (((hAct j).mul_bdd
        (Finset.measurable_fun_prod _ fun i' _ => (hReset j) i').aestronglyMeasurable
        (Filter.Eventually.of_forall fun e => finite_density_product_abs_bound _ pPlus hpPlus ((hBound j) e))).mul_bdd (highMarkedResponseProduct_measurable a V η (cReset j) (hcReset j) (fun i => highLocalFieldWithout d k D η c j (x i)) (fun i => highPeriodicTensor d k j (x i)) (fun i => highLocalFrameFeature k j (x i)) y).aestronglyMeasurable
        (Filter.Eventually.of_forall fun e => highMarkedResponseProduct_abs_le_one a V η ha (fun i => highLocalFieldWithout d k D η c j (x i)) (fun i => highPeriodicTensor d k j (x i)) (fun i => highLocalFrameFeature k j (x i)) _ ((hpReset j) e) y))) hDensity j l
    ((by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact Set.disjoint_left.mp (highTorusPatch_disjoint_of_not_neighbor d k j l hjl)
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2))

/-- The exact source overlap factor is established for the complete union
score, after the single variance correction and the genuine local field
decomposition. No covariance or score-energy bound is a premise. -/
theorem highFrameMarkedScore_energy_bound (d k D n) [NeZero k] (hk : 4 ≤ k)
    (π activation) (hAct : ∀ j, Integrable (activation j) (π j))
    (a V η pPlus ha) (hpPlus : 0 ≤ pPlus) (p pReset)
    (hReset : ∀ j i, Measurable fun e => pReset j e i)
    (hBound : ∀ j e i, |pReset j e i| ≤ pPlus)
    (cReset : HighWindowLabels d k → E → HighFrameIndex d D → ℝ)
    (hcReset : ∀ j γ, Measurable fun e => cReset j e γ)
    (c x)
    (hpd : ∀ i, p i ≠ 0)
    (hp : ∀ i b, 0 < ternaryMass a
      _ V b)
    (hpReset : ∀ j e i b, 0 ≤ ternaryMass a
      (coefficientRegression η (fun i => highLocalFieldWithout d k D η c j (x i))
        (fun i => highPeriodicTensor d k j (x i))
        (fun i => highLocalFrameFeature k j (x i)) (cReset j e) i) V b)
    (hDensity : ∀ j, ∫ e, activation j e * ∏ i, pReset j e i ∂π j = 0) :
    ∫ y, (∑ j, highFrameMarkedScore d k D n π activation a V η p pReset cReset c x j y)^2
      ∂Measure.pi (fun i => ternaryIndexMeasure a
        (highFrameField d k η _ _) V
        ha fun b => (hp i b).le) ≤
      (3^d : ℕ) * ∑ j, ∫ y,
        highFrameMarkedScore d k D n π activation a V η p pReset cReset c x j y^2
        ∂Measure.pi fun i => ternaryIndexMeasure a
          (highFrameField d k η (fun l => highFramePolynomial (c l)) (x i)) V
          ha fun b => (hp i b).le := by
  apply finite_overlap_variance_bound _
    _
    _ _
  · intro j l
    exact ⟨highNeighborLabels_symmetric d k j l, highNeighborLabels_symmetric d k l j⟩
  · intro j
    convert highNeighborLabels_card_le d k j using 1
    simp
  · exact highFrameMarkedScore_orthogonal d k D n hk π activation hAct a V η pPlus ha hpPlus
      p pReset hReset hBound cReset hcReset c x hpd hp hpReset hDensity

end ActualField

def highNormalizedDesignLaw (p : Covariate d → ℝ) :=
  (cubeVolume d).withDensity fun x => ENNReal.ofReal (highNormalizedDensity p x)

theorem high_normalized_design_probability (p)
    (hp : Measurable p) (a b) (ha : 0 < a)
    (hb : ∀ᵐ x ∂cubeVolume d, a ≤ p x ∧ p x ≤ b) : IsProbabilityMeasure (highNormalizedDesignLaw p) :=
  normalizedDensityTernaryParameter_design_probability p hp a b ha hb

/-- The exact source C_sharp, obtained from one raw density floor and one
normalizing mass floor in the selected likelihood. -/
def highFixedScoreDenominator (pMinus cMass : ℝ) := (pMinus ^ 2 * cMass)⁻¹

theorem high_fixed_score_denominator_pos (hp : 0 < pMinus) (hc : 0 < cMass) :
    0 < highFixedScoreDenominator pMinus cMass := by
  unfold highFixedScoreDenominator
  positivity

theorem finset_sum_cardinality (F : ℕ → ℝ) :
    ∑ S : Finset (Fin n), F S.card =
      ∑ r ∈ Finset.range (n + 1), n.choose r * F r := by
  have h := Finset.sum_powerset (Finset.univ : Finset (Fin n)) fun S => F S.card
  simp at h
  rw [h]
  congr! with r hr
  simpa using
      Finset.sum_powersetCard r (Finset.univ : Finset (Fin n)) F

theorem iid_local_energy_le_factorial_spatial_series [MeasurableSpace α]
    (μ) [IsProbabilityMeasure μ] (n A) (hA : MeasurableSet A)
    (E) (hE : Integrable E (Measure.pi fun _ : Fin n => μ))
    (H : (S : Finset _) → (S → α) → ℝ)
    (hH : ∀ S, Integrable (H S) (Measure.pi fun _ => μ.restrict A))
    (hHn : ∀ S z, 0 ≤ H S z)
    (hdom : ∀ S x, x ∈ designMembershipCell n A S → E x ≤ H S fun i => x i.val)
    (ψ) (hψ : 0 ≤ ψ) (J : ℕ → ℝ) (hJ : ∀ r, 0 ≤ J r)
    (hspatial : ∀ S, ∫ z, H S z ∂Measure.pi (fun _ => μ.restrict A) ≤ ψ ^ S.card * J S.card) :
    ∫ x, E x ∂Measure.pi (fun _ => μ) ≤
      ∑ r ∈ Finset.range (n + 1), (n * ψ) ^ r / r.factorial * J r := by
  refine ((by
    calc
      _ ≤ _ :=
        (by
          rw [(by
            have hcover : ⋃ S : Finset _, designMembershipCell n A S = univ := by
              apply Set.eq_univ_of_forall
              intro x
              apply Set.mem_iUnion.mpr
              use Finset.univ.filter fun i => x i ∈ A
              rw [design_membership_cell_iff]
              simp
            rw [← setIntegral_univ, ← hcover]
            exact integral_iUnion_fintype (design_membership_cell_measurable n A hA)
              ((by
                intro s t hst
                grind [design_membership_cell_iff])) fun S => hE.integrableOn : ∫ x, E x ∂Measure.pi (fun _ => μ) =
            ∑ S : Finset _, ∫ x in designMembershipCell n A S, E x
              ∂Measure.pi fun _ => μ)]
          apply Finset.sum_le_sum
          intro S hS
          have hm : (Measure.pi _).restrict (designMembershipCell n A S) =
              Measure.pi fun i => μ.restrict _ :=
            Measure.restrict_pi_pi _ _
          have hs := measurePreserving_piEquivPiSubtypeProd
            (fun i => μ.restrict (if i ∈ S then A else Aᶜ)) fun i => i ∈ S
          have hι : Subtype.fintype _ = Finset.Subtype.fintype S := Subsingleton.elim _ _
          rw [hι] at hs
          have hp : Integrable (fun z : (S → α) × ({i : Fin n // i ∉ S} → α) => H S z.1)
              ((Measure.pi (fun _ : S => μ.restrict A)).prod
                (Measure.pi (fun _ : {i : Fin n // i ∉ S} => μ.restrict Aᶜ))) := by
            have hh := (hH S).mul_prod (integrable_const 1
              (μ := Measure.pi fun _ : {i : Fin n // i ∉ S} => μ.restrict Aᶜ))
            measurability
          have hselected : Integrable (fun x : Fin n → α => H S (fun i : S => x i.val))
              ((Measure.pi (fun _ : Fin n => μ)).restrict (designMembershipCell n A S)) := by
            have hin : (fun i => μ.restrict (if i.val ∈ S then A else Aᶜ)) =
                fun _ : S => μ.restrict A := by
              simp
            have hout : (fun i => μ.restrict (if i.val ∈ S then A else Aᶜ)) =
                fun _ : {i : Fin n // i ∉ S} => μ.restrict Aᶜ := by
              grind
            rw [hin, hout] at hs
            have hh := (hs.integrable_comp_emb (MeasurableEquiv.piEquivPiSubtypeProd _
              _).measurableEmbedding).mpr hp
            measurability
          calc
            _ ≤ ∫ x in designMembershipCell n A S, H S (fun i : S => x i.val) ∂Measure.pi (fun _ : Fin n => μ) := by
              apply integral_mono_ae hE.integrableOn hselected
              filter_upwards [ae_restrict_mem (design_membership_cell_measurable n A hA S)] with x hx
              grind
            _ = (μ.real Aᶜ) ^ (n - S.card) * ∫ z, H S z ∂Measure.pi (fun _ : S => μ.restrict A) :=
              (by
                let μi := fun i => μ.restrict (if i ∈ S then A else Aᶜ)
                have hm : (Measure.pi _).restrict (designMembershipCell n A S) = Measure.pi μi :=
                  Measure.restrict_pi_pi _ _
                have hs := measurePreserving_piEquivPiSubtypeProd μi fun i => i ∈ S
                have hι : Subtype.fintype _ = Finset.Subtype.fintype S := Subsingleton.elim _ _
                rw [hι] at hs
                have he := hs.integral_comp' fun z => (H S) z.1
                change ∫ x, (H S) fun i => x i.val ∂Measure.pi μi = _ at he
                rw [hm, he]
                have hin : (fun i => μi i.val) = fun _ : S => μ.restrict A := by
                  grind
                have hout : (fun i => μi i.val) =
                    fun _ : {i : Fin n // i ∉ S} => μ.restrict Aᶜ := by
                  grind
                rw [hin, hout]
                have hint := integral_prod_mul (μ := Measure.pi fun _ => μ.restrict A)
                  (ν := Measure.pi fun _ : {i : Fin n // i ∉ S} => μ.restrict Aᶜ) (H S) fun _ => 1
                simp only [mul_one] at hint
                have hcard : Fintype.card {i : Fin n // i ∉ S} = n - S.card := by
                  simp
                exact hint.trans (by
                    simp [Measure.real, Measure.pi_univ, hcard]
                    ring))
            _ ≤ _ := by
              exact (mul_le_mul_of_nonneg_right (pow_le_one₀ measureReal_nonneg measureReal_le_one) (integral_nonneg (hHn S))).trans_eq (one_mul _) : ∫ x, E x ∂Measure.pi (fun _ => μ) ≤
          ∑ S : Finset _, ∫ z, H S z ∂Measure.pi fun _ => μ.restrict A)
      _ ≤ ∑ S : Finset _, ψ ^ S.card * J S.card :=
        Finset.sum_le_sum (by grind)
      _ = _ := by
        rw [finset_sum_cardinality fun r => ψ ^ r * J r]
        grind : ∫ x, E x ∂Measure.pi (fun _ => μ) ≤
    ∑ r ∈ Finset.range (n + 1), n.choose r * ψ ^ r * J r)).trans ?_
  apply Finset.sum_le_sum
  intro r hr
  exact LE.le.trans_eq (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div r n) (by positivity)) (hJ r)) (by ring)

theorem fintype_probability_pi_restrict_withDensity [Fintype κ]
    [MeasurableSpace α] (μ) [IsProbabilityMeasure μ]
    (f) (hf : Measurable f) (hprob : IsProbabilityMeasure (μ.withDensity f))
    (A : Set α) (hA : MeasurableSet A) :
    Measure.pi (fun _ => (μ.withDensity f).restrict A) =
      (Measure.pi fun _ : κ => μ.restrict A).withDensity fun x => ∏ i, f (x i) := by
  rw [← Measure.restrict_pi_pi _ _,
    (by
      apply Measure.pi_eq
      intro s hs
      rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator]
      · have he x :
            (Set.pi Set.univ s).indicator (fun x => ∏ i, f (x i)) x =
              ∏ i, (s i).indicator f (x i) := by
          by_cases h : ∀ i, x i ∈ s i
          · simp_all
          · obtain ⟨i, hi⟩ := not_forall.mp h
            have hz : ∏ j, (s j).indicator f (x j) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) (by simp_all)
            simp_all
        simp_rw [he]
        let G := fun i => (s i).indicator f
        have hG : ∀ i, Measurable (G i) := fun i => hf.indicator (hs i)
        change ∫⁻ x, ∏ i, G i _ ∂Measure.pi _ = _
        rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _
          (iIndepFun_pi (by fun_prop))
          (by fun_prop)]
        apply Finset.prod_congr rfl
        intro i _
        rw [(measurePreserving_eval _ i).lintegral_comp (hG i)]
        change ∫⁻ b, (s i).indicator f b ∂μ = _
        simp_all
      · exact MeasurableSet.univ_pi hs : Measure.pi (fun _ => μ.withDensity f) =
      (Measure.pi fun _ : κ => μ).withDensity fun x => ∏ i, f (x i)),
    restrict_withDensity (MeasurableSet.univ_pi (by measurability)),
    Measure.restrict_pi_pi]

def selectedRawLikelihood {κ α : Type*} [Fintype κ]
    (p : α → ℝ) (q : α → Fin 3 → ℝ) (x : κ → α) (y : κ → Fin 3) :=
  (∏ i, p (x i)) * ∏ i, q (x i) (y i)

def selectedConditionalScoreEnergy [Fintype κ]
    (p q)
    (R : (κ → α) → (κ → Fin 3) → ℝ) (x) :=
  ∑ y : κ → Fin 3, (∏ i, q (x i) (y i)) * (R x y / selectedRawLikelihood p q x y) ^ 2

def selectedRawSquareEnergy {κ α : Type*} [Fintype κ]
    (R : (κ → α) → (κ → Fin 3) → ℝ) (x) :=
  ∑ y : κ → Fin 3, R x y ^ 2

theorem selected_score_density_cancel [Fintype κ]
    (m) (hm : 0 < m) (p q R) (x : κ → α)
    (hp : ∀ i, 0 < p (x i)) (hq : ∀ i y, 0 < q (x i) y) :
    (∏ i, p (x i) / m) * selectedConditionalScoreEnergy p q R x =
      ∑ y : κ → Fin 3,
        (m ^ Fintype.card κ * selectedRawLikelihood p q x y)⁻¹ * R x y ^ 2 := by
  unfold selectedConditionalScoreEnergy
  rw [Finset.mul_sum]
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_univ]
  grind [selectedRawLikelihood]

theorem selected_raw_inverse_floor [Fintype κ]
    (m pMinus cMass) (hpMinus : 0 < pMinus) (hcMass : 0 < cMass)
    (hm : pMinus ≤ m) (p q)
    (x : κ → α) (y)
    (hp : ∀ i, pMinus ≤ p (x i)) (hq : ∀ i, cMass ≤ q (x i) (y i)) :
    (m ^ Fintype.card κ * selectedRawLikelihood p q x y)⁻¹ ≤
      highFixedScoreDenominator pMinus cMass ^ Fintype.card κ := by
  have hfac i : pMinus ^ 2 * cMass ≤ m * (p (x i) * q (x i) (y i)) := by
    have hp0 : 0 ≤ p (x i) := by grind
    have hh := mul_le_mul hm (mul_le_mul (hp i) (hq i) hcMass.le hp0) (by positivity) (hpMinus.le.trans hm)
    nlinarith
  have hprod : (pMinus ^ 2 * cMass) ^ Fintype.card κ ≤
      m ^ Fintype.card κ * selectedRawLikelihood p q x y := by
    calc
      _ = ∏ _i : κ, pMinus ^ 2 * cMass := by simp
      _ ≤ ∏ i, m * (p (x i) * q (x i) (y i)) :=
        Finset.prod_le_prod₀ fun _ _ => by positivity (by grind)
      _ = _ := by unfold selectedRawLikelihood; simp [Finset.prod_mul_distrib]
  unfold highFixedScoreDenominator
  rw [inv_pow]
  gcongr

theorem normalized_selected_score_density_cancel_ae [Fintype κ]
    [MeasurableSpace α] (μ) [IsProbabilityMeasure μ]
    (A) (hA : MeasurableSet A) (m) (hm : 0 < m)
    (p q)
    (R : (κ → α) → (κ → Fin 3) → ℝ)
    (hp : ∀ x ∈ A, 0 < p x) (hq : ∀ x ∈ A, ∀ y, 0 < q x y) :
    (fun x => (∏ i, ENNReal.ofReal (p (x i) / m)).toReal *
      selectedConditionalScoreEnergy p q R x) =ᵐ[Measure.pi fun _ : κ => μ.restrict A]
      fun x => ∑ y : κ → Fin 3,
        (m ^ Fintype.card κ * selectedRawLikelihood p q x y)⁻¹ * R x y ^ 2 := by
  have hmem : ∀ᵐ x ∂Measure.pi fun _ : κ => μ.restrict A, ∀ i, x i ∈ A :=
    ae_all_iff.mpr fun i => Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem hA)
  filter_upwards [hmem] with x hx
  have he : (∏ i, ENNReal.ofReal (p (x i) / m)).toReal = ∏ i, p (x i) / m := by
    rw [ENNReal.toReal_prod]
    apply Finset.prod_congr rfl
    intro i hi
    exact ENNReal.toReal_ofReal (div_nonneg (by grind) hm.le)
  grind [selected_score_density_cancel]

theorem normalized_selected_score_energy_integrable_bound [Fintype κ]
    [MeasurableSpace α] (μ) [IsProbabilityMeasure μ]
    (A) (hA : MeasurableSet A) (m pMinus cMass)
    (hpMinus : 0 < pMinus) (hcMass : 0 < cMass) (hm : pMinus ≤ m)
    (p) (hpMeas : Measurable p) (q)
    (hqMeas : ∀ y, Measurable fun x => q x y)
    (R : (κ → α) → (κ → Fin 3) → ℝ) (hR : ∀ y, Measurable fun x => R x y)
    (hprob : IsProbabilityMeasure (μ.withDensity fun x => ENNReal.ofReal (p x / m)))
    (hp : ∀ x ∈ A, pMinus ≤ p x) (hq : ∀ x ∈ A, ∀ y, cMass ≤ q x y)
    (hRaw : Integrable (selectedRawSquareEnergy R) (Measure.pi fun _ => μ.restrict A)) :
    Integrable (selectedConditionalScoreEnergy p q R)
      (Measure.pi fun _ => (μ.withDensity fun z => ENNReal.ofReal (p z / m)).restrict A) ∧
    ∫ x, selectedConditionalScoreEnergy p q R x
      ∂Measure.pi (fun _ => (μ.withDensity fun z => ENNReal.ofReal (p z / m)).restrict A) ≤
      highFixedScoreDenominator pMinus cMass ^ Fintype.card κ *
        ∫ x, selectedRawSquareEnergy R x ∂Measure.pi fun _ => μ.restrict A := by
  have hm0 := hpMinus.trans_le hm
  have hpp x (hx : x ∈ A) : 0 < p x := by grind
  have hqp x (hx : x ∈ A) y : 0 < q x y := by grind
  let W := fun x => ∑ y : κ → Fin 3,
    (m ^ Fintype.card κ * selectedRawLikelihood p q x y)⁻¹ * R x y ^ 2
  have hWMeas : Measurable W := by
    apply Finset.measurable_sum
    unfold selectedRawLikelihood
    fun_prop
  have hmem : ∀ᵐ x ∂Measure.pi fun _ : κ => μ.restrict A, ∀ i, x i ∈ A :=
    ae_all_iff.mpr fun i => Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem hA)
  have hWbound : ∀ᵐ x ∂Measure.pi fun _ => μ.restrict A,
      0 ≤ W x ∧ W x ≤ highFixedScoreDenominator pMinus cMass ^ Fintype.card κ * selectedRawSquareEnergy R x := by
    filter_upwards [hmem] with x hx
    constructor
    · apply Finset.sum_nonneg
      intro y hy
      have hL : 0 < selectedRawLikelihood p q x y := mul_pos (Finset.prod_pos (by grind)) (Finset.prod_pos (by grind))
      positivity
    · unfold W selectedRawSquareEnergy
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro y hy
      exact mul_le_mul_of_nonneg_right
        (by grind [selected_raw_inverse_floor]) (sq_nonneg _)
  have hJ := hRaw.const_mul (highFixedScoreDenominator pMinus cMass ^ Fintype.card κ)
  have hWI := by
    apply hJ.mono' hWMeas.aestronglyMeasurable
    filter_upwards [hWbound] with x hx
    simpa [abs_of_nonneg hx.1] using hx.2
  constructor
  · rw [fintype_probability_pi_restrict_withDensity μ _ (by fun_prop) hprob A hA]
    apply (integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.prod_lt_top (by simp))).mpr
    exact hWI.congr (normalized_selected_score_density_cancel_ae μ A hA m hm0 p q R hpp hqp).symm
  rw [(by
    rw [fintype_probability_pi_restrict_withDensity μ _ (by fun_prop) hprob A hA]
    have hfP : Measurable fun x : κ → α => ∏ i, ENNReal.ofReal (p (x i) / m) :=
      by fun_prop
    rw [integral_withDensity_eq_integral_toReal_smul
      (μ := Measure.pi fun _ => μ.restrict A) hfP
      (Filter.Eventually.of_forall fun _ => ENNReal.prod_lt_top (by simp))
      (selectedConditionalScoreEnergy p q R)]
    apply integral_congr_ae
    exact normalized_selected_score_density_cancel_ae μ A hA m hm0 p q R hpp hqp : ∫ x, selectedConditionalScoreEnergy p q R x
    ∂Measure.pi (fun _ => (μ.withDensity fun z => ENNReal.ofReal (p z / m)).restrict A) =
    ∫ x, ∑ y : κ → Fin 3,
      (m ^ Fintype.card κ * selectedRawLikelihood p q x y)⁻¹ * R x y ^ 2
        ∂Measure.pi fun _ => μ.restrict A)]
  calc
    _ ≤ _ :=
      integral_mono_ae hWI hJ (hWbound.mono (by simp))
    _ = _ := integral_const_mul _ _

end
end NearlyMinimax
