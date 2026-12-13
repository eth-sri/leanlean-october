module

public import NearlyMinimax.HighRawObservable

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false

namespace NearlyMinimax

section
/-! Actual marginal likelihoods of latent experiments. -/

variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]

/-- Tonelli gives the genuine density of the data marginal. -/
theorem map_snd_prod_withDensity {ν : Measure Ω} [SFinite ν] {μ : Measure Z} [SFinite μ]
    {f : Ω × Z → ℝ≥0∞} (hf : Measurable f) :
    ((ν.prod μ).withDensity f).map Prod.snd =
      μ.withDensity (fun z => ∫⁻ ω, f (ω,z) ∂ν) := by
  apply Measure.ext_of_lintegral
  intro G hG
  have hGm : Measurable (fun z : Ω × Z => G z.2) := hG.comp measurable_snd
  rw [lintegral_map hG measurable_snd,
    lintegral_withDensity_eq_lintegral_mul _ hf hGm,
    lintegral_prod_symm' _ (hf.mul hGm),
    lintegral_withDensity_eq_lintegral_mul _ hf.lintegral_prod_left' hG]
  apply lintegral_congr
  intro z
  exact lintegral_mul_const (G z) (hf.comp (measurable_id.prodMk measurable_const))

variable (ν : Measure Ω) [IsProbabilityMeasure ν]

/-- Positive actual likelihoods have a positive data marginal likelihood. -/
theorem integral_likelihood_pos
    (f : Ω → ℝ) (hf : Measurable f) (C : ℝ) (hpos : ∀ ω, 0 < f ω)
    (hbound : ∀ ω, f ω ≤ C) : 0 < ∫ ω, f ω ∂ν := by
  rw [integral_pos_iff_support_of_nonneg (fun ω => (hpos ω).le) (by
      apply Integrable.of_bound hf.aestronglyMeasurable C
      exact Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hpos ω).le]
        exact hbound ω)]
  have hs : Function.support f = univ := by
    ext ω
    simp only [Function.mem_support, mem_univ, iff_true]
    grind
  simp [hs]
end

section
/-! The exact marginal data density of the actual high mass-tilted experiment. -/

variable {Ω : Type*} [MeasurableSpace Ω]

section
variable {d : ℕ} (ν : Measure Ω)

def highMarginalRawLikelihood (n : ℕ) (a V : ℝ)
    (p F : Ω → Covariate d → ℝ) (z : (Fin n → Covariate d) × (Fin n → Fin 3)) : ℝ :=
  ∫ ω, highRawSampleLikelihood n a V (p ω) (F ω) z ∂ν

theorem highMarginalRawLikelihood_measurable [SFinite ν]
    (n : ℕ) (a V : ℝ) (p F : Ω → Covariate d → ℝ)
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F)) :
    Measurable (highMarginalRawLikelihood ν n a V p F) :=
  (highRawSampleLikelihood_joint_measurable n a V hp hF).stronglyMeasurable.integral_prod_left'.measurable

end

variable {d : ℕ} (ν : Measure Ω) [IsProbabilityMeasure ν] (n : ℕ) {a V P : ℝ} (hP : 0 ≤ P)
  (ha : a ≠ 0) (p F : Ω → Covariate d → ℝ) (hp : Measurable (Function.uncurry p))
  (hF : Measurable (Function.uncurry F))
include hP ha hp hF

omit hP ha

/-- The genuine mixture sample density, with the actual constant G_n. -/
theorem highMassTilt_index_marginal_density
    (aRaw bRaw : ℝ) (haRaw : 0 < aRaw) (ha : a ≠ 0)
    (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw)
    (hq : ∀ ω x y, 0 ≤ ternaryMass a (F ω x) V y) :
    (highSampleIndexKernel n a V hp hF) ∘ₘ
        (massPowerTilt ν (fun ω => highRawDensityMass (p ω)) n) =
      (highSampleReference d n).withDensity (fun z => ENNReal.ofReal
        (highMarginalRawLikelihood ν n a V p F z /
          massPowerNormalizer ν (fun ω => highRawDensityMass (p ω)) n)) := by
  let m := fun ω => highRawDensityMass (p ω)
  have hm := highRawDensityMass_joint_measurable hp
  have hb (ω : Ω) :=
    highRawDensityMass_mem_Icc hp.of_uncurry_left haRaw
      (Eventually.of_forall (hraw ω))
  have hG := massPowerNormalizer_pos ν hm n haRaw hb
  let _ := massPowerTilt_isProbability ν hm n haRaw hb
  have hpabs (ω : Ω) (x : Covariate d) : |p ω x| ≤ |bRaw| := by
    grind
  let L : Ω × ((Fin n → Covariate d) × (Fin n → Fin 3)) → ℝ := fun z =>
    highRawSampleLikelihood n a V (p z.1) (F z.1) z.2 / massPowerNormalizer ν m n
  have hL : Measurable L := (highRawSampleLikelihood_joint_measurable n a V hp hF).div_const _
  have hLb (z) : 0 ≤ L z ∧ L z ≤ |bRaw|^n / massPowerNormalizer ν m n := by
    exact ⟨div_nonneg
      (Finset.prod_nonneg (fun i _ => mul_nonneg (haRaw.le.trans (hraw z.1 _).1) (hq z.1 _ _))) hG.le, div_le_div_of_nonneg_right ((le_abs_self _).trans
      (highRawSampleLikelihood_abs_le (abs_nonneg _) (hpabs z.1) ha (hq z.1))) hG.le⟩
  rw [← Measure.snd_compProd, Measure.snd,
    massPowerTilt_highSample_compProd haRaw hraw]
  have map_snd_prod_withDensity_ofReal :
      ((ν.prod (highSampleReference d n)).withDensity (fun z => ENNReal.ofReal (L z))).map Prod.snd =
        (highSampleReference d n).withDensity (fun z => ENNReal.ofReal (∫ ω, L (ω,z) ∂ν)) := by
    rw [map_snd_prod_withDensity hL.ennreal_ofReal]
    congr 1
    funext z
    refine (ofReal_integral_eq_lintegral_ofReal ?_ (Eventually.of_forall fun ω => (hLb _).1)).symm
    apply Integrable.of_bound (hL.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (|bRaw|^n / massPowerNormalizer ν m n)
    exact Eventually.of_forall fun ω => by
      change ‖L (ω,z)‖ ≤ (|bRaw|^n / massPowerNormalizer ν m n)
      rw [Real.norm_eq_abs, abs_of_nonneg (hLb _).1]
      simp [*]
  rw [map_snd_prod_withDensity_ofReal]
  congr 1
  funext z
  simp only [L, integral_div, highMarginalRawLikelihood, m]
end

section
/-! Borel decoding of the actual three response atoms. -/

attribute [local instance] Classical.propDecidable

variable {d n : ℕ} (a : ℝ) (ha : 0 < a)

def decodeTernaryResponse (y : ℝ) : Fin 3 :=
  if y = -a then 0 else if y = 0 then 1 else 2

include ha in
theorem decodeTernaryResponse_value {y : Fin 3} :
    decodeTernaryResponse a (ternaryValue a y) = y := by
  have han : a ≠ -a := by linarith
  fin_cases y <;> simp [decodeTernaryResponse, ternaryValue, neg_ne_zero.mpr ha.ne', ha.ne', han]

def decodeDesignResponse (z : Fin n → Observation d) :
    (Fin n → Covariate d) × (Fin n → Fin 3) :=
  (fun i => (z i).1, fun i => decodeTernaryResponse a (z i).2)

theorem decodeDesignResponse_measurable :
    Measurable (decodeDesignResponse (d := d) (n := n) a) := by
  apply Measurable.prodMk
  · fun_prop
  · apply measurable_pi_lambda
    intro i
    exact (show Measurable (decodeTernaryResponse a) by
      apply Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
      exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const measurable_const).comp (measurable_snd.comp (measurable_pi_apply i))

include ha

theorem decodeDesignResponse_encode
    {z : (Fin n → Covariate d) × (Fin n → Fin 3)} :
    decodeDesignResponse a (encodeDesignResponse a z) = z := by
  apply Prod.ext
  · rfl
  · funext i
    exact decodeTernaryResponse_value a ha
end

section
/-! Genuine posterior Fisher-energy contraction, proved by expanding a
nonnegative weighted square. -/

variable {Ω : Type*} [MeasurableSpace Ω]

end

section
/-! The actual observed-data score: the averaged genuine likelihood derivative
 divided by the averaged genuine likelihood. -/

variable {J : Type*} [Fintype J] [LinearOrder J]

section
variable {E : Type*} [MeasurableSpace E] {d : ℕ} {dependent : J → J → Prop}
  (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
  (ν : Measure (HistoryMarked dependent E)) (π : Measure E) (activation : E → ℝ) (n : ℕ)
  (a V η : ℝ) (p F : HistoryMarked dependent E → Covariate d → ℝ)
  (z : (Fin n → Covariate d) × (Fin n → Fin 3))

def highMarginalLikelihoodDerivative : ℝ :=
  ∫ ω, highHistoryLikelihoodDerivative hsymm π activation n a V η p F ω z ∂ν

def highMarginalIndexScore : ℝ :=
  highMarginalLikelihoodDerivative hsymm ν π activation n a V η p F z /
    highMarginalRawLikelihood ν n a V p F z

def highMarginalRealScore
    (z : Fin n → Observation d) : ℝ :=
  highMarginalIndexScore hsymm ν π activation n a V η p F (decodeDesignResponse a z)

end

section
variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] {d : ℕ}
  {dependent : J → J → Prop} (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
  (ν : Measure (HistoryMarked dependent E)) [SFinite ν] (π : Measure E) [SFinite π]
  {activation : E → ℝ} (ham : Measurable activation) (n : ℕ) (a V η : ℝ)
  {p F : HistoryMarked dependent E → Covariate d → ℝ}
  (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F))
include ham hp hF

theorem highMarginalRealScore_measurable :
    Measurable (highMarginalRealScore hsymm ν π activation n a V η p F) :=
  (show Measurable (highMarginalIndexScore hsymm ν π activation n a V η p F) from
  (highHistoryLikelihoodDerivative_measurable ham n a V η p F hp
  hF).stronglyMeasurable.integral_prod_left'.measurable.div
  (highMarginalRawLikelihood_measurable ν n a V p F hp hF)).comp
    (decodeDesignResponse_measurable a)

end

variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] {d : ℕ}
  {dependent : J → J → Prop} (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
  (ν : Measure (HistoryMarked dependent E)) [IsProbabilityMeasure ν] (π : Measure E)
  [IsProbabilityMeasure π] {activation : E → ℝ} (ham : Measurable activation) {Ba : ℝ}
  (hBa : 0 ≤ Ba) (habound : ∀ e, |activation e| ≤ Ba) {n : ℕ} {a V η aRaw bRaw B : ℝ}
  (ha : 0 < a) (haRaw : 0 < aRaw) (hB : 0 ≤ B)
  {p F : HistoryMarked dependent E → Covariate d → ℝ}
  (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F))
  (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw)
  (hq : ∀ ω x y, 0 < ternaryMass a (F ω x) V y) {H : (Fin n → Observation d) → ℝ}
  (hH : Measurable H) (hHb : ∀ z, |H z| ≤ B)
include ham hBa habound ha haRaw hB hraw hq hH hHb

/-- Actual marginal score testing has the genuine averaged derivative
as its density; all Fubini integrability is derived from primitive bounds. -/
theorem highMarginalIndexScore_integral :
    (∫ z, H (encodeDesignResponse a z) *
      highMarginalIndexScore hsymm ν π activation n a V η p F z
      ∂(highSampleIndexKernel n a V hp hF) ∘ₘ
        (massPowerTilt ν (fun ω => highRawDensityMass (p ω)) n)) =
      (massPowerNormalizer ν (fun ω => highRawDensityMass (p ω)) n)⁻¹ *
        ∫ z : HistoryMarked dependent E × ((Fin n → Covariate d) × (Fin n → Fin 3)),
          H (encodeDesignResponse a z.2) *
            highHistoryLikelihoodDerivative hsymm π activation n a V η p F z.1 z.2
          ∂ν.prod (highSampleReference d n) := by
  let m := fun ω => highRawDensityMass (p ω)
  have hb (ω) :=
    highRawDensityMass_mem_Icc hp.of_uncurry_left haRaw
      (Eventually.of_forall (hraw ω))
  have hG := massPowerNormalizer_pos ν (m := m) (highRawDensityMass_joint_measurable hp) n haRaw hb
  have hpb (ω : HistoryMarked dependent E) (x : Covariate d) : |p ω x| ≤ |bRaw| := by
    grind
  have hL (z) : 0 < highMarginalRawLikelihood ν n a V p F z := by
    apply integral_likelihood_pos ν _
      (@highRawSampleLikelihood_joint_measurable _ _ _ n a V p F hp hF).of_uncurry_right (|bRaw|^n)
    · exact fun ω => highRawSampleLikelihood_pos n a V p F (fun ω x => haRaw.trans_le (hraw ω x).1) hq ω z
    · exact fun ω => (le_abs_self _).trans
        (@highRawSampleLikelihood_abs_le _ n a V |bRaw| (abs_nonneg _) _ _ (hpb ω) ha.ne'
          (fun x y => (hq ω x y).le) z)
  have hdens : Measurable (fun z => ENNReal.ofReal
      (highMarginalRawLikelihood ν n a V p F z / massPowerNormalizer ν m n)) :=
    ((highMarginalRawLikelihood_measurable ν n a V p F hp hF).div_const _).ennreal_ofReal
  rw [@highMassTilt_index_marginal_density _ _ _ ν _ n a V p F hp hF aRaw bRaw haRaw ha.ne' hraw
    (fun ω x y => (hq ω x y).le),
    integral_withDensity_eq_integral_toReal_smul hdens (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (hL _).le hG.le), smul_eq_mul]
  have hi : Integrable (fun z : HistoryMarked dependent E × ((Fin n → Covariate d) × (Fin n → Fin 3)) =>
      H (encodeDesignResponse a z.2) *
        highHistoryLikelihoodDerivative (dependent := dependent) hsymm π activation n a V η p F z.1 z.2)
      (ν.prod (highSampleReference d n)) := by
    apply Integrable.of_bound
      (((hH.comp (@encodeDesignResponse_measurable _ _ a)).comp measurable_snd).mul
        (@highHistoryLikelihoodDerivative_measurable _ _ _ _ _ _ _ dependent hsymm π _ activation ham n a V η p F hp hF)).aestronglyMeasurable
      (B * ((Fintype.card J : ℝ) * (Ba * |bRaw|^n) + η^2 * (|bRaw|^n * ((n : ℝ)/a^2))))
    exact Eventually.of_forall fun z => by
      change ‖H (encodeDesignResponse a z.2) *
        highHistoryLikelihoodDerivative (dependent := dependent) hsymm π activation n a V η p F z.1 z.2‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hHb _) (highHistoryLikelihoodDerivative_abs_le π hsymm activation Ba hBa
        habound a V η |bRaw| (abs_nonneg _) ha p F hpb (fun ω x y => (hq ω x y).le) z.1 z.2)
        (abs_nonneg _) hB
  trans (massPowerNormalizer ν m n)⁻¹ *
      ∫ z, H (encodeDesignResponse a z) *
        highMarginalLikelihoodDerivative hsymm ν π activation n a V η p F z
        ∂highSampleReference d n
  · rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      dsimp only [highMarginalIndexScore]
      grind
  congr 1
  rw [MeasureTheory.integral_prod_symm _ hi]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    dsimp only [highMarginalLikelihoodDerivative]
    rw [integral_const_mul]

end

section
/-! Actual tilted observable means are the means under the observed-data
mixture kernel, on the original real sample space. -/

variable {Ω : Type*} [MeasurableSpace Ω]

theorem highTiltedObservableMean_eq_dataMean {d : ℕ} {ν : Measure Ω} [IsProbabilityMeasure ν]
    {n : ℕ} {a V aRaw bRaw B : ℝ} (ha : a ≠ 0) (haRaw : 0 < aRaw) (hB : 0 ≤ B)
    {p F : Ω → Covariate d → ℝ}
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F))
    (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw)
    (hq : ∀ ω x y, 0 ≤ ternaryMass a (F ω x) V y)
    {H : (Fin n → Observation d) → ℝ} (hH : Measurable H) (hHb : ∀ z, |H z| ≤ B) :
    highTiltedObservableMean ν a V hp hF H =
      ∫ z, H z ∂(highRealSampleKernel n a V hp hF) ∘ₘ
        (massPowerTilt ν (fun ω => highRawDensityMass (p ω)) n) := by
  have hb (ω) :=
    highRawDensityMass_mem_Icc hp.of_uncurry_left haRaw
      (Eventually.of_forall (hraw ω))
  let _ := massPowerTilt_isProbability ν (highRawDensityMass_joint_measurable hp) n haRaw hb
  let _ := highRealSampleKernel_markov n a hp hF haRaw hraw ha hq
  refine (probability_kernel_integral ?_).symm
  apply Integrable.of_bound hH.aestronglyMeasurable B
  simp [*]
end

section
/-! Genuine observed-data score derivative for the actual high experiment. -/

variable {J : Type*} [Fintype J] [LinearOrder J]

variable {dependent : J → J → Prop} (hrefl : ∀ j, dependent j j)
  (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) {Δ : ℕ} (hΔ : 1 ≤ Δ)
  (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ) {T Ba : ℝ} (hBa : 0 ≤ Ba)
  {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] {π : Measure E}
  [IsProbabilityMeasure π] {activation : E → ℝ} (hactivation : Measurable activation)
  (hcenter : ∫ e, activation e ∂π = 0) (habound : ∀ e, |activation e| ≤ Ba)
  (hsmall : T * Ba / historyReferenceRho Δ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2)) {d : ℕ} {n : ℕ}
  (a v η aRaw bRaw : ℝ) (ha : 0 < a) (haRaw : 0 < aRaw)
  {p F : HistoryMarked dependent E → Covariate d → ℝ}
  (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F))
  (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw)
  (hq : ∀ u ∈ Icc 0 T, ∀ ω x y, 0 < ternaryMass a (F ω x) (v - η ^ 2 * u) y)
  (hmass : ∀ u ∈ Icc 0 T,
      (historyMarkedPrior dependent Δ u π activation).map (fun ω => highRawDensityMass (p ω)) =
      (historyMarkedPrior dependent Δ 0 π activation).map (fun ω => highRawDensityMass (p ω)))
  {H : (Fin n → Observation d) → ℝ} (hH : Measurable H) {B : ℝ} (hB : 0 ≤ B)
  (hHb : ∀ z, |H z| ≤ B)
include hrefl hsymm hΔ hlabels hBa hactivation hcenter habound hsmall ha haRaw hraw hq hmass hH hB hHb

theorem historyMarkedPrior_dataMean_score_hasDerivAt
    {t : ℝ} (ht : 0 < t) (htT : t < T) :
    HasDerivAt (fun u => ∫ z, H z ∂(highRealSampleKernel n a (v - η^2*u) hp hF) ∘ₘ
      (massPowerTilt (historyMarkedPrior dependent Δ u π activation)
        (fun ω => highRawDensityMass (p ω)) n))
      (∫ z, H z * highMarginalRealScore hsymm
        (historyMarkedPrior dependent Δ t π activation) π activation n a (v - η^2*t) η p F z
        ∂(highRealSampleKernel n a (v - η^2*t) hp hF) ∘ₘ
          (massPowerTilt (historyMarkedPrior dependent Δ t π activation)
            (fun ω => highRawDensityMass (p ω)) n)) t := by
  have hq0 (u : ℝ) (hu : u ∈ Icc 0 T) (ω : HistoryMarked dependent E) (x : Covariate d) (y : Fin 3) :=
    (hq u hu ω x y).le
  have hprob (u : ℝ) (hu : u ∈ Icc 0 T) :
      IsProbabilityMeasure (historyMarkedPrior dependent Δ u π activation) := by
    have hs :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu.2 hBa)
        (historyReferenceRho_pos Δ).le).trans hsmall
    refine historyMarkedPrior_probability hrefl hsymm hΔ hlabels hu.1 hBa ?_ hcenter habound hs
    apply Integrable.of_bound hactivation.aestronglyMeasurable Ba
    simp [*]
  let _ := hprob t ⟨ht.le, htT.le⟩
  have hd :
      HasDerivAt (fun u => highTiltedObservableMean (historyMarkedPrior dependent Δ u π activation) a (v - η ^ 2 * u) hp hF H)
        ((massPowerNormalizer (historyMarkedPrior dependent Δ 0 π activation)
          (fun ω => highRawDensityMass (p ω)) n)⁻¹ *
          ((-η ^ 2 * ∫ ω, highRawObservableVarianceDerivative a (v - η ^ 2 * t) (p ω) (F ω) H
            ∂historyMarkedPrior dependent Δ t π activation) +
            historyMarkedPriorGenerator hsymm Δ t π activation
              (fun ω => highRawObservable a (v - η ^ 2 * t) (p ω) (F ω) H))) t := by
    have hpb (ω : HistoryMarked dependent E) (x : Covariate d) : |p ω x| ≤ |bRaw| := by
      grind
    have hc := (historyMarkedPrior_rawObservable_hasDerivAt hrefl hsymm hΔ hlabels ht htT hBa π hactivation habound hsmall ha
        (abs_nonneg _) hB hp hF hpb (fun u hu => hq0 u ⟨hu.1.le, hu.2.le⟩) hH hHb).const_mul ((massPowerNormalizer (historyMarkedPrior dependent Δ 0 π activation)
      (fun ω => highRawDensityMass (p ω)) n)⁻¹)
    apply hc.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht htT] with u hu
    exact historyMarkedPrior_tiltedObservable_eq_raw hrefl hsymm hΔ hlabels hBa hactivation hcenter habound hsmall ha haRaw hraw hq0 hmass hH hB hHb ⟨hu.1.le, hu.2.le⟩
  have hpb (ω : HistoryMarked dependent E) (x : Covariate d) : |p ω x| ≤ |bRaw| := by
    grind
  let ν := historyMarkedPrior dependent Δ t π activation
  let V := v - η^2*t
  have he :
      (∫ z, H z * highMarginalRealScore hsymm ν π activation n a V η p F z
        ∂(highRealSampleKernel n a V hp hF) ∘ₘ
          (massPowerTilt ν (fun ω => highRawDensityMass (p ω)) n)) =
        (massPowerNormalizer ν (fun ω => highRawDensityMass (p ω)) n)⁻¹ *
          ∫ z : HistoryMarked dependent E × ((Fin n → Covariate d) × (Fin n → Fin 3)),
            H (encodeDesignResponse a z.2) *
              highHistoryLikelihoodDerivative hsymm π activation n a V η p F z.1 z.2
            ∂ν.prod (highSampleReference d n) := by
    have hm : Measurable (fun z => H z *
        highMarginalRealScore hsymm ν π activation n a V η p F z) :=
      hH.mul (highMarginalRealScore_measurable hsymm ν π hactivation n a V η hp hF)
    rw [highRealSampleKernel, ← Measure.map_comp _ _ (encodeDesignResponse_measurable),
      integral_map_of_stronglyMeasurable (encodeDesignResponse_measurable) hm.stronglyMeasurable]
    convert highMarginalIndexScore_integral hsymm ν π hactivation hBa habound ha haRaw hB hp hF hraw (hq t ⟨ht.le,htT.le⟩) hH hHb using 1
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      dsimp only [highMarginalRealScore]
      rw [decodeDesignResponse_encode a ha]
  let ν := historyMarkedPrior dependent Δ t π activation
  let V := v - η^2*t
  let P := |bRaw|
  have hP : 0 ≤ P := abs_nonneg _
  have hq' := hq0 t ⟨ht.le,htT.le⟩
  have hi :
      (∫ z : HistoryMarked dependent E × ((Fin n → Covariate d) × (Fin n → Fin 3)),
        H (encodeDesignResponse a z.2) *
          highHistoryLikelihoodDerivative hsymm π activation n a V η p F z.1 z.2
        ∂ν.prod (highSampleReference d n)) =
        (-η^2 * ∫ ω, highRawObservableVarianceDerivative a V (p ω) (F ω) H ∂ν) +
          ∑ j, ∫ z : HistoryMarked dependent E × E,
            highRawObservable a V (p (historyMarkedAppend hsymm j z))
              (F (historyMarkedAppend hsymm j z)) H * activation z.2 ∂ν.prod π := by
    let Q := HistoryMarked dependent E × ((Fin n → Covariate d) × (Fin n → Fin 3))
    let μ := ν.prod (highSampleReference d n)
    let test : Q → ℝ := fun z => H (encodeDesignResponse a z.2)
    let A : J → Q → ℝ := fun j z =>
      highAppendLikelihoodAction hsymm π activation a V p F j z.1 z.2
    let D : Q → ℝ := fun z => highRawSampleVarianceDerivative a V (p z.1) (F z.1) z.2
    have htest : Measurable test := (hH.comp (encodeDesignResponse_measurable)).comp measurable_snd
    have hiA (j : J) : Integrable (fun z => test z * A j z) μ := by
      apply Integrable.of_bound (htest.mul
        (highAppendLikelihoodAction_measurable hactivation hp hF)).aestronglyMeasurable
        (B * (Ba * P^n))
      exact Eventually.of_forall fun z => by
        change ‖H (encodeDesignResponse a z.2) *
          highAppendLikelihoodAction hsymm π activation a V p F j z.1 z.2‖ ≤ _
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hHb _) (highAppendLikelihoodAction_abs_le π hBa
          habound hP ha.ne' hpb hq') (abs_nonneg _) hB
    have hiD : Integrable (fun z => test z * D z) μ := by
      apply Integrable.of_bound (htest.mul
        (highRawSampleVarianceDerivative_joint_measurable hp hF)).aestronglyMeasurable
        (B * (P^n * ((n : ℝ)/a^2)))
      exact Eventually.of_forall fun z => by
        change ‖H (encodeDesignResponse a z.2) * highRawSampleVarianceDerivative a V (p z.1) (F z.1) z.2‖ ≤ _
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hHb _) (highRawSampleVarianceDerivative_abs_le ha hP (hpb _) (hq' _))
          (abs_nonneg _) hB
    have heD : (∫ z, test z * D z ∂μ) =
        ∫ ω, highRawObservableVarianceDerivative a V (p ω) (F ω) H ∂ν := MeasureTheory.integral_prod _ hiD
    calc
      _ = ∫ z, ((∑ j, test z * A j z) - η^2 * (test z * D z)) ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun z => by
          dsimp only [highHistoryLikelihoodDerivative, test, A, D]
          rw [mul_sub, Finset.mul_sum]
          ring
      _ = (∑ j, ∫ z, test z * A j z ∂μ) - η^2 * ∫ z, test z * D z ∂μ := by
        rw [integral_sub (integrable_finsetSum _ (fun j _ => hiA j)) (hiD.const_mul _),
          integral_finsetSum _ (fun j _ => hiA j), integral_const_mul]
      _ = _ := by
        rw [heD]
        have hs : (∑ j, ∫ z, test z * A j z ∂μ) =
            ∑ j, ∫ z : HistoryMarked dependent E × E,
              highRawObservable a V (p (historyMarkedAppend hsymm j z))
                (F (historyMarkedAppend hsymm j z)) H * activation z.2 ∂ν.prod π := by
          apply Finset.sum_congr rfl
          intro j _
          exact (highAppendLikelihoodAction_prior_observable π hsymm ν hactivation hBa habound hP hB ha.ne' hp hF hpb hq' hH hHb j).symm
        linarith
  rw [hi, massPowerNormalizer_eq_of_massLaw (highRawDensityMass_joint_measurable hp) (hmass t ⟨ht.le,htT.le⟩)] at he
  rw [he]
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht htT] with u hu
  let _ := hprob u ⟨hu.1.le,hu.2.le⟩
  exact (highTiltedObservableMean_eq_dataMean ha.ne' haRaw hB hp hF hraw
    (hq0 u ⟨hu.1.le,hu.2.le⟩) hH hHb).symm

omit hq hmass hH hB hHb in
theorem historyMarkedPrior_dataMean_absolutelyContinuous
    (hq : ∀ u ∈ Icc 0 T, ∀ ω x y, 0 ≤ ternaryMass a (F ω x) (v - η ^ 2 * u) y)
    (hmass : ∀ u ∈ Icc 0 T,
      (historyMarkedPrior dependent Δ u π activation).map (fun ω => highRawDensityMass (p ω)) =
      (historyMarkedPrior dependent Δ 0 π activation).map (fun ω => highRawDensityMass (p ω)))
    {H : (Fin n → Observation d) → ℝ} (hH : Measurable H)
    {B : ℝ} (hB : 0 ≤ B) (hHb : ∀ z, |H z| ≤ B)
    (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval
      (fun u => ∫ z, H z ∂(highRealSampleKernel n a (v - η^2*u) hp hF) ∘ₘ
        (massPowerTilt (historyMarkedPrior dependent Δ u π activation)
          (fun ω => highRawDensityMass (p ω)) n)) 0 T := by
  obtain ⟨K, hK⟩ :
      ∃ K : NNReal, LipschitzOnWith K
      (fun u => highTiltedObservableMean (historyMarkedPrior dependent Δ u π activation) a (v - η ^ 2 * u) hp hF H) (Icc 0 T) := by
    have hpb (ω : HistoryMarked dependent E) (x : Covariate d) : |p ω x| ≤ |bRaw| := by
      grind
    obtain ⟨K, hK⟩ := historyMarkedPrior_rawObservable_exists_lipschitz hrefl hsymm hΔ hlabels hBa π hactivation habound hsmall ha (abs_nonneg _) hB hp hF hpb hq hH hHb
    let c := (massPowerNormalizer (historyMarkedPrior dependent Δ 0 π activation)
      (fun ω => highRawDensityMass (p ω)) n)⁻¹
    refine ⟨⟨|c| * K, mul_nonneg (abs_nonneg _) K.coe_nonneg⟩, ?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu w hw
    rw [historyMarkedPrior_tiltedObservable_eq_raw hrefl hsymm hΔ hlabels hBa hactivation hcenter habound hsmall ha haRaw hraw hq hmass hH hB hHb hu,
      historyMarkedPrior_tiltedObservable_eq_raw hrefl hsymm hΔ hlabels hBa hactivation hcenter habound hsmall ha haRaw hraw hq hmass hH hB hHb hw]
    change dist (c * _) (c * _) ≤ |c| * (K : ℝ) * dist u w
    rw [Real.dist_eq, ← mul_sub, abs_mul]
    have hh := hK.dist_le_mul u hu w hw
    rw [Real.dist_eq] at hh
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (abs_nonneg c)
  have he (u : ℝ) (hu : u ∈ Icc 0 T) :
      highTiltedObservableMean (historyMarkedPrior dependent Δ u π activation) a (v - η^2*u) hp hF H =
      ∫ z, H z ∂(highRealSampleKernel n a (v - η^2*u) hp hF) ∘ₘ
        (massPowerTilt (historyMarkedPrior dependent Δ u π activation)
          (fun ω => highRawDensityMass (p ω)) n) := by
    let _ := historyMarkedPrior_probability hrefl hsymm hΔ hlabels hu.1 hBa (by
          apply Integrable.of_bound hactivation.aestronglyMeasurable Ba
          simp [*]) hcenter habound
        ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu.2 hBa)
          (historyReferenceRho_pos Δ).le).trans hsmall)
    exact highTiltedObservableMean_eq_dataMean ha.ne' haRaw hB hp hF hraw (hq u hu) hH hHb
  have hKd : LipschitzOnWith K
      (fun u => ∫ z, H z ∂(highRealSampleKernel n a (v - η^2*u) hp hF) ∘ₘ
        (massPowerTilt (historyMarkedPrior dependent Δ u π activation)
          (fun ω => highRawDensityMass (p ω)) n)) (Icc 0 T) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu w hw
    rw [← he u hu, ← he w hw]
    exact hK.dist_le_mul u hu w hw
  rw [← uIcc_of_le hT] at hKd
  exact hKd.absolutelyContinuousOnInterval

end

section
/-! Genuine observed-data score centering follows from the proved derivative
identity and actual probability normalization. -/

variable {J : Type*} [Fintype J] [LinearOrder J]

variable {dependent : J → J → Prop} (hrefl : ∀ j, dependent j j)
  {hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i} {Δ : ℕ} (hΔ : 1 ≤ Δ)
  (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ) {T Ba : ℝ} (hBa : 0 ≤ Ba)
  {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] {π : Measure E}
  [IsProbabilityMeasure π] {activation : E → ℝ} (hactivation : Measurable activation)
  (hcenter : ∫ e, activation e ∂π = 0) (habound : ∀ e, |activation e| ≤ Ba)
  (hsmall : T * Ba / historyReferenceRho Δ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2)) {d : ℕ} {n : ℕ}
  {a v η aRaw bRaw : ℝ} (ha : 0 < a) (haRaw : 0 < aRaw)
  {p F : HistoryMarked dependent E → Covariate d → ℝ}
  {hp : Measurable (Function.uncurry p)} {hF : Measurable (Function.uncurry F)}
  (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw)
  (hq : ∀ u ∈ Icc 0 T, ∀ ω x y, 0 < ternaryMass a (F ω x) (v - η ^ 2 * u) y)
  (hmass : ∀ u ∈ Icc 0 T,
      (historyMarkedPrior dependent Δ u π activation).map (fun ω => highRawDensityMass (p ω)) =
      (historyMarkedPrior dependent Δ 0 π activation).map (fun ω => highRawDensityMass (p ω)))
include hrefl hΔ hlabels hBa hactivation hcenter habound hsmall ha haRaw hraw hq hmass

theorem historyMarkedPrior_dataScore_centered_ae
    : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Icc 0 T →
      (∫ z, highMarginalRealScore hsymm
        (historyMarkedPrior dependent Δ t π activation) π activation n a (v - η^2*t) η p F z
        ∂(highRealSampleKernel n a (v - η^2*t) hp hF) ∘ₘ
          (massPowerTilt (historyMarkedPrior dependent Δ t π activation)
            (fun ω => highRawDensityMass (p ω)) n)) = 0 := by
  have h0 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (0 : ℝ) := by simp [ae_iff]
  have hT : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ T := by simp [ae_iff]
  filter_upwards [h0, hT] with t ht0 htT
  intro ht
  have ht' := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have htT := lt_of_le_of_ne ht.2 htT
  have he : (fun u => ∫ z, (1 : ℝ) ∂(highRealSampleKernel n a (v - η^2*u) hp hF) ∘ₘ
      (massPowerTilt (historyMarkedPrior dependent Δ u π activation)
        (fun ω => highRawDensityMass (p ω)) n)) =ᶠ[𝓝 t] (fun _ => 1) := by
    filter_upwards [Ioo_mem_nhds ht' htT] with u hu
    let _ := historyMarkedPrior_probability hrefl hsymm hΔ hlabels hu.1.le hBa (by
          apply Integrable.of_bound hactivation.aestronglyMeasurable Ba
          simp [*]) hcenter habound
        ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu.2.le hBa)
          (historyReferenceRho_pos Δ).le).trans hsmall)
    have hb (ω) :=
      highRawDensityMass_mem_Icc hp.of_uncurry_left haRaw
        (Eventually.of_forall (hraw ω))
    let _ := massPowerTilt_isProbability (historyMarkedPrior dependent Δ u π activation) (highRawDensityMass_joint_measurable hp) n haRaw hb
    let _ := highRealSampleKernel_markov n a hp hF haRaw hraw ha.ne'
      (fun ω x y => (hq u ⟨hu.1.le,hu.2.le⟩ ω x y).le)
    simp
  simpa only [one_mul] using (historyMarkedPrior_dataMean_score_hasDerivAt hrefl hsymm hΔ hlabels hBa hactivation hcenter habound hsmall a v η aRaw bRaw ha haRaw hp hF
      hraw hq hmass measurable_const (B := 1) (by norm_num) (fun _ => by norm_num) ht' htT).unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq he)
end

section
/-! Actual posterior score L2 and Fisher contraction under marginalization. -/

variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]

variable (ν : Measure Ω)

def posteriorMeanScore (L D : Ω × Z → ℝ) (z : Z) : ℝ :=
  (∫ ω, D (ω,z) ∂ν) / (∫ ω, L (ω,z) ∂ν)

theorem posteriorMeanScore_measurable [SFinite ν]
    {L D : Ω × Z → ℝ} (hL : Measurable L) (hD : Measurable D) :
    Measurable (posteriorMeanScore ν L D) :=
  hD.stronglyMeasurable.integral_prod_left'.measurable.div
    hL.stronglyMeasurable.integral_prod_left'.measurable

/-- Genuine marginal Fisher energy contracts the true latent Fisher
energy. The premises are primitive likelihood/derivative integrability. -/
theorem posteriorMeanScore_memLp_energy [IsProbabilityMeasure ν]
    {μ : Measure Z} [SFinite μ] {L D : Ω × Z → ℝ}
    (hLm : Measurable L) (hDm : Measurable D) (hLp : ∀ z, 0 < L z)
    {LC DC G : ℝ} (hG : 0 < G) (hLb : ∀ z, L z ≤ LC) (hDb : ∀ z, |D z| ≤ DC)
    (hE : Integrable (fun z => D z^2 / L z) (ν.prod μ)) :
    let ρ := μ.withDensity (fun z => ENNReal.ofReal ((∫ ω, L (ω,z) ∂ν) / G))
    MemLp (posteriorMeanScore ν L D) 2 ρ ∧
      (∫ z, (posteriorMeanScore ν L D z)^2 ∂ρ) ≤
        G⁻¹ * ∫ z, D z^2 / L z ∂ν.prod μ := by
  let M := fun z => ∫ ω, L (ω,z) ∂ν
  let A := fun z => ∫ ω, D (ω,z) ∂ν
  let E := fun z => ∫ ω, D (ω,z)^2 / L (ω,z) ∂ν
  let R := posteriorMeanScore ν L D
  let ρ := μ.withDensity (fun z => ENNReal.ofReal (M z / G))
  have hM : Measurable M := hLm.stronglyMeasurable.integral_prod_left'.measurable
  have hA : Measurable A := hDm.stronglyMeasurable.integral_prod_left'.measurable
  have hR := posteriorMeanScore_measurable ν hLm hDm
  have hden (z) : 0 < M z := integral_likelihood_pos ν _
    (hLm.comp (measurable_id.prodMk measurable_const)) LC
    (fun ω => hLp (ω,z)) (fun ω => hLb (ω,z))
  have hiL (z) : Integrable (fun ω => L (ω,z)) ν := by
    apply Integrable.of_bound (hLm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable LC
    exact Eventually.of_forall fun ω => by
      change ‖L (ω,z)‖ ≤ LC
      rw [Real.norm_eq_abs, abs_of_nonneg (hLp _).le]
      exact hLb _
  have hiD (z) : Integrable (fun ω => D (ω,z)) ν := by
    apply Integrable.of_bound (hDm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable DC
    simp [*]
  have hE0 (z) : 0 ≤ E z := integral_nonneg (fun ω => div_nonneg (sq_nonneg _) (hLp _).le)
  have hEnergy : ∀ᵐ z ∂μ, (M z / G) * R z^2 ≤ G⁻¹ * E z := by
    filter_upwards [hE.prod_left_ae] with z hEz
    let L' : Ω → ℝ := fun ω => L (ω,z)
    let D' : Ω → ℝ := fun ω => D (ω,z)
    have hL : ∀ ω, 0 < L' ω := fun ω => hLp (ω,z)
    have hc : (∫ ω, D' ω ∂ν)^2 / (∫ ω, L' ω ∂ν) ≤ ∫ ω, D' ω ^ 2 / L' ω ∂ν := by
      let r := (∫ ω, D' ω ∂ν) / (∫ ω, L' ω ∂ν)
      have he (ω : Ω) : (D' ω - r * L' ω)^2 / L' ω =
          D' ω^2 / L' ω - 2*r*D' ω + r^2*L' ω := by
        field_simp [(hL ω).ne']
        ring
      have hn : 0 ≤ ∫ ω, (D' ω - r * L' ω)^2 / L' ω ∂ν :=
        integral_nonneg (fun ω => div_nonneg (sq_nonneg _) (hL ω).le)
      have hv : (∫ ω, (D' ω - r * L' ω)^2 / L' ω ∂ν) =
          (∫ ω, D' ω^2 / L' ω ∂ν) - 2*r*(∫ ω, D' ω ∂ν) + r^2*(∫ ω, L' ω ∂ν) := by
        simp_rw [he]
        have hv1 := integral_add (hEz.sub ((hiD z).const_mul (2*r))) ((hiL z).const_mul (r^2))
        rw [integral_sub' hEz ((hiD z).const_mul (2*r)), integral_const_mul, integral_const_mul] at hv1
        simpa only [Pi.sub_apply] using hv1
      rw [hv] at hn
      have hr : -2*r*(∫ ω, D' ω ∂ν) + r^2*(∫ ω, L' ω ∂ν) =
          -(∫ ω, D' ω ∂ν)^2 / (∫ ω, L' ω ∂ν) := by
        dsimp only [r]
        field_simp [(hden z).ne']
        ring
      grind
    have halg : (M z / G) * R z^2 = G⁻¹ * (A z^2 / M z) := by
      dsimp only [R, posteriorMeanScore, A, M]
      field_simp [(hden z).ne',hG.ne'] <;> ring
    rw [halg]
    gcongr
  have hiE : Integrable (fun z => G⁻¹ * E z) μ := hE.integral_prod_right.const_mul _
  have hweighted : Integrable (fun z => (M z/G) * R z^2) μ := by
    apply hiE.mono' ((hM.div_const _).mul (hR.pow_const 2)).aestronglyMeasurable
    filter_upwards [hEnergy] with z hz
    change ‖(M z/G) * R z^2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (hden z).le hG.le) (sq_nonneg _))]
    order
  have hdens := (hM.div_const G).ennreal_ofReal
  refine ⟨(memLp_two_iff_integrable_sq hR.aestronglyMeasurable).2 (by
      apply (integrable_withDensity_iff_integrable_smul' hdens (Eventually.of_forall fun _ =>
        ENNReal.ofReal_lt_top)).2
      simpa only [ENNReal.toReal_ofReal (div_nonneg (hden _).le hG.le), smul_eq_mul] using hweighted), ?_⟩
  change (∫ z, R z^2 ∂ρ) ≤ _
  rw [integral_withDensity_eq_integral_toReal_smul hdens (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (hden _).le hG.le), smul_eq_mul]
  apply LE.le.trans_eq (integral_mono_ae hweighted hiE hEnergy)
  rw [integral_const_mul, ← MeasureTheory.integral_prod_symm _ hE]
end

section
/-! Actual observed-data Fisher energy is bounded by genuine latent
append/heat likelihood Fisher energy. -/

variable {J : Type*} [Fintype J] [LinearOrder J]

theorem highMarginalRealScore_memLp_energy {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] {d : ℕ}
    {dependent : J → J → Prop} {hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i}
    {ν : Measure (HistoryMarked dependent E)} [IsProbabilityMeasure ν]
    {π : Measure E} [IsProbabilityMeasure π] {activation : E → ℝ} (ham : Measurable activation)
    {Ba : ℝ} (hBa : 0 ≤ Ba) (habound : ∀ e, |activation e| ≤ Ba)
    {n : ℕ} {a V η aRaw bRaw : ℝ} (ha : 0 < a) (haRaw : 0 < aRaw)
    {p F : HistoryMarked dependent E → Covariate d → ℝ}
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F))
    (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw)
    (hq : ∀ ω x y, 0 < ternaryMass a (F ω x) V y)
    (hE : Integrable (fun z : HistoryMarked dependent E × ((Fin n → Covariate d) × (Fin n → Fin 3)) =>
      (highHistoryLikelihoodDerivative hsymm π activation n a V η p F z.1 z.2)^2 /
        highRawSampleLikelihood n a V (p z.1) (F z.1) z.2) (ν.prod (highSampleReference d n))) :
    let P := (highRealSampleKernel n a V hp hF) ∘ₘ
      (massPowerTilt ν (fun ω => highRawDensityMass (p ω)) n)
    MemLp (highMarginalRealScore hsymm ν π activation n a V η p F) 2 P ∧
      (∫ z, (highMarginalRealScore hsymm ν π activation n a V η p F z)^2 ∂P) ≤
        (massPowerNormalizer ν (fun ω => highRawDensityMass (p ω)) n)⁻¹ *
          ∫ z : HistoryMarked dependent E × ((Fin n → Covariate d) × (Fin n → Fin 3)),
            (highHistoryLikelihoodDerivative hsymm π activation n a V η p F z.1 z.2)^2 /
              highRawSampleLikelihood n a V (p z.1) (F z.1) z.2 ∂ν.prod (highSampleReference d n) := by
  let μ := highSampleReference d n
  let L : HistoryMarked dependent E × ((Fin n → Covariate d) × (Fin n → Fin 3)) → ℝ := fun z =>
    highRawSampleLikelihood n a V (p z.1) (F z.1) z.2
  let D : HistoryMarked dependent E × ((Fin n → Covariate d) × (Fin n → Fin 3)) → ℝ := fun z =>
    highHistoryLikelihoodDerivative hsymm π activation n a V η p F z.1 z.2
  let m := fun ω => highRawDensityMass (p ω)
  let G := massPowerNormalizer ν m n
  have hb (ω) :=
    highRawDensityMass_mem_Icc hp.of_uncurry_left haRaw
      (Eventually.of_forall (hraw ω))
  have hG := massPowerNormalizer_pos ν (highRawDensityMass_joint_measurable hp) n haRaw hb
  have hpb (ω : HistoryMarked dependent E) (x : Covariate d) : |p ω x| ≤ |bRaw| := by
    grind
  have hLp (z) : 0 < L z := highRawSampleLikelihood_pos n a V p F
    (fun ω x => haRaw.trans_le (hraw ω x).1) hq z.1 z.2
  have hLb (z) : L z ≤ |bRaw|^n := (le_abs_self _).trans
    (highRawSampleLikelihood_abs_le (abs_nonneg _) (hpb z.1) ha.ne'
      (fun x y => (hq z.1 x y).le))
  have hDb (z) : |D z| ≤ (Fintype.card J : ℝ) * (Ba * |bRaw|^n) +
      η^2 * (|bRaw|^n * ((n : ℝ)/a^2)) :=
    highHistoryLikelihoodDerivative_abs_le π hsymm activation Ba hBa habound a V η |bRaw| (abs_nonneg _) ha p F hpb (fun ω x y => (hq ω x y).le) z.1 z.2
  have he := posteriorMeanScore_memLp_energy ν
    (highRawSampleLikelihood_joint_measurable n a V hp hF)
    (highHistoryLikelihoodDerivative_measurable ham n a V η p F hp hF)
    hLp hG hLb hDb hE
  have hden := highMassTilt_index_marginal_density ν n p F hp hF aRaw bRaw haRaw ha.ne'
    hraw (fun ω x y => (hq ω x y).le)
  let Pi := (highSampleIndexKernel n a V hp hF) ∘ₘ massPowerTilt ν m n
  have hpost : posteriorMeanScore ν L D = highMarginalIndexScore hsymm ν π activation n a V η p F := rfl
  change MemLp (posteriorMeanScore ν L D) 2
      (μ.withDensity (fun z => ENNReal.ofReal ((∫ ω, L (ω,z) ∂ν) / G))) ∧ _ at he
  rw [hpost] at he
  change Pi = μ.withDensity (fun z => ENNReal.ofReal ((∫ ω, L (ω,z) ∂ν) / G)) at hden
  rw [← hden] at he
  have hmap : (highRealSampleKernel n a V hp hF) ∘ₘ massPowerTilt ν m n =
      Pi.map (encodeDesignResponse a) := (Measure.map_comp _ _ (encodeDesignResponse_measurable)).symm
  have hR := highMarginalRealScore_measurable hsymm ν π ham n a V η hp hF
  have hcomp : (fun z => highMarginalRealScore hsymm ν π activation n a V η p F
      (encodeDesignResponse a z)) = highMarginalIndexScore hsymm ν π activation n a V η p F := by
    funext z
    exact congrArg (highMarginalIndexScore hsymm ν π activation n a V η p F)
      (decodeDesignResponse_encode a ha)
  dsimp only
  rw [hmap]
  constructor
  · apply (memLp_map_measure_iff hR.aestronglyMeasurable (encodeDesignResponse_measurable).aemeasurable).2
    simpa only [Function.comp_def, hcomp] using he.1
  · rw [integral_map_of_stronglyMeasurable (encodeDesignResponse_measurable) (hR.pow_const 2).stronglyMeasurable]
    grind
end

end NearlyMinimax
