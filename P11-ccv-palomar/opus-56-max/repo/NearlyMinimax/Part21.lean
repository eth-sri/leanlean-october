module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part05
public import NearlyMinimax.Part14
public import NearlyMinimax.Part15
public import NearlyMinimax.Part16
public import NearlyMinimax.Part20

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax
section
variable {Ω : Type*} [MeasurableSpace Ω]

def highRawObservable (n a V p F)
    (H : (Fin n → Observation d) → ℝ) :=
  ∫ z, H (encodeDesignResponse a z) * highRawSampleLikelihood n a V p F z
    ∂highSampleReference d n

def highRawObservableVarianceDerivative (n a V p F)
    (H : (Fin n → Observation d) → ℝ) :=
  ∫ z, H (encodeDesignResponse a z) * highRawSampleVarianceDerivative n a V p F z
    ∂highSampleReference d n

theorem highRawObservable_measurable (n a V)
    (p F : Ω → Covariate d → ℝ) (hp : Measurable (Function.uncurry p))
    (hF : Measurable (Function.uncurry F)) (H)
    (hH : Measurable H) : Measurable fun ω => highRawObservable n a V (p ω) (F ω) H := (((hH.comp (encodeDesignResponse_measurable a)).comp measurable_snd).mul
      (highRawSampleLikelihood_joint_measurable n a V p F hp hF)).stronglyMeasurable.integral_prod_right'.measurable

theorem highRawObservable_abs_le (n a V P B) (hP : 0 ≤ P) (hB : 0 ≤ B)
    (p F) (hp : ∀ x, |p x| ≤ P) (ha : a ≠ 0)
    (hq : ∀ x y, 0 ≤ ternaryMass a (F x) V y)
    (H : (Fin n → Observation d) → ℝ) (hHb : ∀ z, |H z| ≤ B) :
    |highRawObservable n a V p F H| ≤ B * P ^ n * (highSampleReference d n).real Set.univ := by
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  exact Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hHb _) (highRawSampleLikelihood_abs_le n a V P hP p F hp ha hq z)
      (abs_nonneg _) hB

end

section
variable {Ω : Type*} [MeasurableSpace Ω]

end

section
variable {J : Type*} [Fintype J] [LinearOrder J]

end

section
variable {J : Type*} [Fintype J] [LinearOrder J]

/-- The actual finite density has a Lipschitz constant uniform over unbounded histories. -/
theorem historyMarkedDensity_lipschitzOn (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    (ρ T B) (hρ : 0 < ρ) (hB : 0 ≤ B) [MeasurableSpace E]
    (a) (habound : ∀ e, |a e| ≤ B)
    (hsmall : T * B / ρ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2)) (h : HistoryMarked dependent E) :
    LipschitzOnWith ⟨ρ⁻¹ * Fintype.card J * B * (3 / 2) ^ Fintype.card J, by positivity⟩
      (fun t => historyMarkedDensity dependent ρ t a h) (Icc 0 T) := by
  apply (convex_Icc _ T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    fun u hu => (historyMarkedDensity_hasDerivAt dependent ρ u a h).hasDerivWithinAt
  intro u hu
  exact historyMarkedDensityDerivative_bound dependent hrefl hsymm Δ hlabels ρ u B hρ hu.1 hB a habound
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu.2 hB) hρ.le).trans hsmall) h

/-- In particular, expectation regularity on the entire interval is proved, not assumed. -/
theorem historyMarkedExpectation_absolutelyContinuous (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    (ρ T B) (hρ : 0 < ρ) (hT : 0 ≤ T) (hB : 0 ≤ B)
     [MeasurableSpace E] (μ : Measure (HistoryMarked dependent E)) [IsProbabilityMeasure μ]
    (a) (ha : Measurable a) (habound : ∀ e, |a e| ≤ B)
    (hsmall : T * B / ρ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2))
    (F) (hF : Measurable F)
    (M) (hM : 0 ≤ M) (hFbound : ∀ h, |F h| ≤ M) :
    AbsolutelyContinuousOnInterval (historyMarkedExpectation dependent ρ μ a F) 0 T := by
  have hl : LipschitzOnWith ⟨M * (ρ⁻¹ * Fintype.card J * B * (3 / 2) ^ Fintype.card J), by positivity⟩
    (historyMarkedExpectation dependent ρ μ a F) (Icc 0 T) := by
    let D := ρ⁻¹ * Fintype.card J * B * (3 / 2) ^ Fintype.card J
    have hs : ∀ u ∈ Icc 0 T, u * B / ρ ≤ 1 / (2 + 8 * Δ ^ 2) := fun u hu => (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu.2 hB) hρ.le).trans hsmall
    have hi : ∀ u ∈ Icc 0 T, Integrable _ μ :=
      fun u hu => (by
        apply Integrable.of_bound (hF.mul (historyMarkedDensity_measurable dependent ρ u a ha)).aestronglyMeasurable
          _
        apply Eventually.of_forall
        intro h
        change ‖F h * historyMarkedDensity dependent ρ u a h‖ ≤ _
        rw [Real.norm_eq_abs, abs_mul]
        have hb := historyMarkedDensity_bounds dependent hrefl hsymm Δ hlabels ρ u B hρ hu.1 hB a habound (by grind) h
        have hp :=
          (by positivity : 0 ≤ (1 / 2 : ℝ) ^ Fintype.card J).trans hb.1
        rw [abs_of_nonneg hp]
        exact mul_le_mul (hFbound h) hb.2 hp hM : Integrable (fun h => F h * historyMarkedDensity dependent ρ u a h) μ)
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    rw [Real.dist_eq, historyMarkedExpectation, historyMarkedExpectation, ← integral_sub (hi u hu) (hi v hv)]
    change ‖∫ h, F h * historyMarkedDensity dependent ρ u a h - F h * historyMarkedDensity dependent ρ v a h ∂μ‖ ≤
      M * D * dist u v
    have hb : ∀ᵐ h ∂μ, ‖F h * historyMarkedDensity dependent ρ u a h - F h * historyMarkedDensity dependent ρ v a h‖ ≤
        M * D * dist u v := by
      apply Eventually.of_forall
      intro h
      rw [← mul_sub, norm_mul]
      have hl := (historyMarkedDensity_lipschitzOn dependent hrefl hsymm Δ hlabels ρ T B hρ hB a habound hsmall h).dist_le_mul u hu v hv
      change ‖historyMarkedDensity dependent ρ u a h - historyMarkedDensity dependent ρ v a h‖ ≤ D * dist u v at hl
      exact (mul_le_mul_of_nonneg_right (hFbound h) (norm_nonneg _)).trans
        (by nlinarith)
    simpa using norm_integral_le_of_norm_le_const hb
  rw [← uIcc_of_le hT] at hl
  exact hl.absolutelyContinuousOnInterval
end

section
variable {J : Type*} [Fintype J] [LinearOrder J]

theorem historyMarkedPrior_variable_observable_lipschitz (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ) (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    (T B) (hB : 0 ≤ B) [MeasurableSpace E]
    (π) [IsProbabilityMeasure π] (a) (ha : Measurable a)
    (habound : ∀ e, |a e| ≤ B)
    (hsmall : T * B / historyReferenceRho Δ ≤ 1 / (2 + 8 * Δ ^ 2))
    (G : ℝ → HistoryMarked dependent E → ℝ) (hGM : ∀ u, Measurable (G u))
    (M) (hM : 0 ≤ M) (hGb : ∀ u ∈ Icc 0 T, ∀ h, |G u h| ≤ M)
    (K) (hGlip : ∀ h, LipschitzOnWith K (fun u => G u h) (Icc 0 T)) :
    LipschitzOnWith
      ⟨K * (3 / 2) ^ Fintype.card J +
        M * ((historyReferenceRho Δ)⁻¹ * Fintype.card J * B * (3 / 2) ^ Fintype.card J),
        by have hρ := historyReferenceRho_pos Δ; positivity⟩
      (fun u => ∫ h, G u h ∂historyMarkedPrior dependent Δ u π a) (Icc 0 T) := by
  let μ := historyMarkedReference dependent Δ π
  let _ := historyMarkedReference_probability dependent hrefl hsymm Δ hΔ hlabels π
  let ρ := historyReferenceRho Δ
  let C := (3 / 2 : ℝ) ^ Fintype.card J
  let D := ρ⁻¹ * Fintype.card J * B * C
  have hρ := historyReferenceRho_pos Δ
  have hs u (hu : u ∈ Icc 0 T) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu.2 hB) hρ.le).trans hsmall
  have hφ u (hu : u ∈ Icc 0 T) h :
      ‖historyMarkedDensity dependent ρ u a h‖ ≤ C := by
    have hb := historyMarkedDensity_bounds dependent hrefl hsymm Δ hlabels ρ u B hρ hu.1 hB a habound (by grind) h
    rw [Real.norm_eq_abs, abs_of_nonneg ((by positivity : 0 ≤ (1 / 2 : ℝ) ^ Fintype.card J).trans hb.1)]
    linarith
  let H := fun u h => G u h * historyMarkedDensity dependent ρ u a h
  have hi u (hu : u ∈ Icc 0 T) : Integrable (H u) μ := by
    apply Integrable.of_bound ((hGM u).mul (historyMarkedDensity_measurable dependent ρ u a ha)).aestronglyMeasurable _
    exact Eventually.of_forall fun h => by
      simpa using mul_le_mul (hGb u hu h) (hφ u hu h) (norm_nonneg _) hM
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rw [historyMarkedPrior_integral_eq_expectation dependent hrefl hsymm Δ hlabels u B hu.1 hB π a ha habound (hs u hu),
    historyMarkedPrior_integral_eq_expectation dependent hrefl hsymm Δ hlabels v B hv.1 hB π a ha habound (hs v hv)]
  change dist (∫ h, H u h ∂μ) (∫ h, H v h ∂μ) ≤ (K * C + M * D) * dist u v
  rw [dist_eq_norm, ← integral_sub (by fun_prop) (by fun_prop)]
  have hb : ∀ᵐ h ∂μ, ‖H u h - H v h‖ ≤ (K * C + M * D) * dist u v := by
    apply Eventually.of_forall
    intro h
    have he : H u h - H v h = (G u h - G v h) * historyMarkedDensity dependent ρ u a h +
      G v h * (historyMarkedDensity dependent ρ u a h - historyMarkedDensity dependent ρ v a h) := by ring
    rw [he]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ K * dist u v * C + M * (D * dist u v) := by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul ((hGlip h).dist_le_mul u hu v hv) (by grind) (norm_nonneg _) (by positivity))
          (mul_le_mul (hGb v hv h) ((historyMarkedDensity_lipschitzOn dependent hrefl hsymm Δ hlabels ρ T B hρ hB a habound hsmall h).dist_le_mul u hu v hv) (norm_nonneg _) hM)
      _ = _ := by ring
  simpa using norm_integral_le_of_norm_le_const hb
end

section
variable {Ω : Type*} [MeasurableSpace Ω]

variable {J : Type*} [Fintype J] [LinearOrder J]

end

section
def highTiltedObservableMean [MeasurableSpace Ω]
    (ν n a V) (p F : Ω → Covariate d → ℝ)
    (hp hF)
    (H : (Fin n → Observation d) → ℝ) :=
  ∫ ω, ∫ z, H z ∂highRealSampleKernel n a V p F hp hF ω
    ∂massPowerTilt ν (fun ω => highRawDensityMass (p ω)) n

variable {J : Type*} [Fintype J] [LinearOrder J]

theorem historyMarkedPrior_tiltedObservable_eq_raw (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ) (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    (T Ba) (hBa : 0 ≤ Ba)
     [MeasurableSpace E] [StandardBorelSpace E]
    (π) [IsProbabilityMeasure π] (activation) (hactivation : Measurable activation)
    (hcenter : ∫ e, activation e ∂π = 0) (habound : ∀ e, |activation e| ≤ Ba)
    (hsmall : T * Ba / historyReferenceRho Δ ≤ 1 / (2 + 8 * Δ ^ 2))
     (n a v η aRaw bRaw) (ha : 0 < a) (haRaw : 0 < aRaw)
    (p F : HistoryMarked dependent E → Covariate d → ℝ)
    (hp hF)
    (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw)
    (hq : ∀ u ∈ Icc 0 T, ∀ ω x y, 0 ≤ ternaryMass a (F ω x) (v - η ^ 2 * u) y)
    (hmass : ∀ u ∈ Icc 0 T,
      (historyMarkedPrior dependent Δ u π activation).map (fun ω => highRawDensityMass (p ω)) =
      (historyMarkedPrior dependent Δ 0 π activation).map fun ω => highRawDensityMass (p ω))
    (H) (hH : Measurable H)
    (B) (hB : 0 ≤ B) (hHb : ∀ z, |H z| ≤ B)
    (t) (ht : t ∈ Icc 0 T) :
    highTiltedObservableMean (historyMarkedPrior dependent Δ t π activation)
      n a (v - η ^ 2 * t) p F hp hF H =
      (massPowerNormalizer (historyMarkedPrior dependent Δ 0 π activation)
        (fun ω => highRawDensityMass (p ω)) n)⁻¹ *
        ∫ ω, highRawObservable n a (v - η ^ 2 * t) (p ω) (F ω) H
          ∂historyMarkedPrior dependent Δ t π activation := by
  let _ := historyMarkedPrior_probability dependent hrefl hsymm Δ hΔ hlabels t Ba ht.1 hBa π
    activation (by
    apply Integrable.of_bound hactivation.aestronglyMeasurable Ba
    simp_all) hcenter habound ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht.2 hBa)
      (historyReferenceRho_pos Δ).le).trans hsmall)
  have massPowerTilt_highReal_observable_mean (ν) [IsProbabilityMeasure ν] (V) (hq : ∀ ω x y, 0 ≤ ternaryMass a (F ω x) V y) : ∫ ω, ∫ z, H z ∂highRealSampleKernel n a V p F hp hF ω
    ∂massPowerTilt ν (fun ω => highRawDensityMass (p ω)) n =
    (massPowerNormalizer ν (fun ω => highRawDensityMass (p ω)) n)⁻¹ *
      ∫ ω, highRawObservable n a V (p ω) (F ω) H ∂ν := by
    let m := fun ω => highRawDensityMass (p ω)
    have hbound ω : aRaw ≤ m ω ∧ m ω ≤ bRaw :=
      highRawDensityMass_mem_Icc _ hp.of_uncurry_left aRaw bRaw haRaw
        (by simp_all)
    let _ := massPowerTilt_isProbability ν m (highRawDensityMass_joint_measurable p hp) n aRaw bRaw haRaw hbound
    let _ := highSampleIndexKernel_markov n a V p F hp hF aRaw bRaw haRaw hraw ha.ne' hq
    have hM : Measurable fun z : (HistoryMarked dependent E) × (Fin n → Covariate d) × (Fin n → Fin 3) =>
        H _ := (hH.comp (encodeDesignResponse_measurable a)).comp measurable_snd
    have hpabs ω x : |p ω x| ≤ |bRaw| := by
      grind
    have he : ∫ z, (fun z => H (encodeDesignResponse a z.2)) z ∂(massPowerTilt ν (fun ω => highRawDensityMass (p ω)) n).compProd
      (highSampleIndexKernel n a V p F hp hF) =
      (massPowerNormalizer ν (fun ω => highRawDensityMass (p ω)) n)⁻¹ *
        ∫ z, highRawSampleLikelihood n a V (p z.1) (F z.1) z.2 * (fun z => H (encodeDesignResponse a z.2)) z
          ∂ν.prod (highSampleReference d n) := by
      let m := fun ω => highRawDensityMass (p ω)
      have hm := highRawDensityMass_joint_measurable p hp
      have hbound ω :=
        highRawDensityMass_mem_Icc (p ω) hp.of_uncurry_left aRaw bRaw haRaw
          (by simp_all)
      have hG := massPowerNormalizer_pos ν m hm n aRaw bRaw haRaw hbound
      have hu0 (z' : (HistoryMarked dependent E) × (Fin n → Covariate d) × (Fin n → Fin 3)) :
          0 ≤ highRawSampleLikelihood n a V (p z'.1) (F z'.1) z'.2 :=
        Finset.prod_nonneg fun i _ => mul_nonneg (by grind)
          (by grind)
      have hD : Measurable fun z' : (HistoryMarked dependent E) × (Fin n → Covariate d) × (Fin n → Fin 3) =>
          ENNReal.ofReal (highRawSampleLikelihood n a V _ _ z'.2 /
            massPowerNormalizer ν m n) :=
        ENNReal.measurable_ofReal.comp ((highRawSampleLikelihood_joint_measurable n a V p F hp hF).div_const _)
      rw [massPowerTilt_highSample_compProd ν n a V p F hp hF aRaw bRaw haRaw hraw,
        integral_withDensity_eq_integral_toReal_smul hD
          (by simp)]
      simp_rw [ENNReal.toReal_ofReal (div_nonneg (hu0 _) hG.le)]
      exact Eq.trans (by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun _ => by ring) (integral_const_mul _ _)
    rw [Measure.integral_compProd (by
      apply Integrable.of_bound hM.aestronglyMeasurable B
      simp_all), MeasureTheory.integral_prod _ (by
      apply Integrable.of_bound ((highRawSampleLikelihood_joint_measurable n a V p F hp hF).mul hM).aestronglyMeasurable
        _
      exact Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
        exact mul_le_mul (highRawSampleLikelihood_abs_le n a V _ (abs_nonneg _) _ _
          (hpabs z.1) ha.ne' (hq z.1) z.2) (hHb _) (abs_nonneg _) (by simp))] at he
    convert he using 1
    · apply integral_congr_ae
      exact Eventually.of_forall fun ω => by
        dsimp
        rw [highRealSampleKernel_apply,
          integral_map_of_stronglyMeasurable (encodeDesignResponse_measurable a) hH.stronglyMeasurable]
    grind [highRawObservable]
  rw [highTiltedObservableMean, massPowerTilt_highReal_observable_mean
    _ _
           (by grind),
    massPowerNormalizer_eq_of_massLaw _ _ _ (highRawDensityMass_joint_measurable p hp) n (hmass t ht)]

theorem historyMarkedPrior_tiltedObservable_hasDerivAt (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm Δ) (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    (T Ba) (hBa : 0 ≤ Ba)
     [MeasurableSpace E] [StandardBorelSpace E]
    (π) [IsProbabilityMeasure π] (activation) (hactivation : Measurable activation)
    (hcenter : ∫ e, activation e ∂π = 0) (habound : ∀ e, |activation e| ≤ Ba)
    (hsmall : T * Ba / historyReferenceRho Δ ≤ 1 / (2 + 8 * Δ ^ 2))
     (n a v η aRaw bRaw) (ha : 0 < a) (haRaw : 0 < aRaw)
    (p F : HistoryMarked dependent E → Covariate d → ℝ)
    (hp hF)
    (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw)
    (hq : ∀ u ∈ Icc 0 T, ∀ ω x y, 0 ≤ ternaryMass a (F ω x) (v - η ^ 2 * u) y)
    (hmass : ∀ u ∈ Icc 0 T,
      (historyMarkedPrior dependent Δ u π activation).map (fun ω => highRawDensityMass (p ω)) =
      (historyMarkedPrior dependent Δ 0 π activation).map fun ω => highRawDensityMass (p ω))
    (H) (hH : Measurable H)
    (B) (hB : 0 ≤ B) (hHb : ∀ z, |H z| ≤ B)
    (t) (ht : 0 < t) (htT : t < T) :
    HasDerivAt (fun u => highTiltedObservableMean (historyMarkedPrior dependent Δ u π activation)
      n a (v - η ^ 2 * u) p F hp hF H)
      ((massPowerNormalizer (historyMarkedPrior dependent Δ 0 π activation)
        (fun ω => highRawDensityMass (p ω)) n)⁻¹ *
        (-η ^ 2 * ∫ ω, highRawObservableVarianceDerivative n a (v - η ^ 2 * t) (p ω) (F ω) H
          ∂historyMarkedPrior dependent Δ t π activation +
          historyMarkedPriorGenerator dependent hsymm Δ t π activation
            fun ω => highRawObservable n a (v - η ^ 2 * t) (p ω) (F ω) H)) t := by
  have hpb ω x : |p ω x| ≤ |bRaw| := by
    grind
  have historyMarkedPrior_rawObservable_hasDerivAt (P) (hP : 0 ≤ P) (hpb : ∀ ω x, |p ω x| ≤ P) : HasDerivAt (fun u => ∫ ω, highRawObservable n a (v - η ^ 2 * u) (p ω) (F ω) H
    ∂historyMarkedPrior dependent Δ u π activation)
    (-η ^ 2 * ∫ ω, highRawObservableVarianceDerivative n a (v - η ^ 2 * t) (p ω) (F ω) H
      ∂historyMarkedPrior dependent Δ t π activation +
      historyMarkedPriorGenerator dependent hsymm Δ t π activation
        fun ω => highRawObservable n a (v - η ^ 2 * t) (p ω) (F ω) H) t := by
    let G := fun u ω =>
      highRawObservable n a (v - η ^ 2 * u) (p ω) (F ω) H
    let G' := fun u ω =>
      -η ^ 2 * highRawObservableVarianceDerivative n a (v - η ^ 2 * u) (p ω) (F ω) H
    let M := B * P ^ n * (highSampleReference d n).real Set.univ
    let M' := η ^ 2 * (B * (P ^ n * (n / a ^ 2)) * (highSampleReference d n).real Set.univ)
    have hM : 0 ≤ M := by positivity
    have hM' : 0 ≤ M' := by positivity
    have hGM u := highRawObservable_measurable n a (v - η ^ 2 * u) p F hp hF H hH
    have hG'M u :=
      (((((hH.comp (encodeDesignResponse_measurable a)).comp measurable_snd).mul
  (highRawSampleVarianceDerivative_joint_measurable n a (v - η ^ 2 * u) p F hp hF)).stronglyMeasurable.integral_prod_right'.measurable : Measurable fun ω => highRawObservableVarianceDerivative n a (v - η ^ 2 * u) (p ω) (F ω) H)).const_mul (-η ^ 2)
    have hGb u (hu : u ∈ Ioo 0 T) ω :=
      highRawObservable_abs_le n a (v - η ^ 2 * u) P B hP hB _ (F ω) (hpb ω)
        ha.ne' (by grind) H hHb
    have hG'b u (hu : u ∈ Ioo 0 T) ω : |G' u ω| ≤ M' := by
      rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg η)]
      exact mul_le_mul_of_nonneg_left ((by
        rw [← Real.norm_eq_abs]
        apply norm_integral_le_of_norm_le_const
        exact Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hHb _) (highRawSampleVarianceDerivative_abs_le n a (v - η ^ 2 * u) P ha hP (p ω) (F ω) (hpb ω) (by grind) z)
            (abs_nonneg _) hB)) (sq_nonneg η)
    have hGD ω u (hu : u ∈ Ioo 0 T) : HasDerivAt (fun u => highRawObservable n a (v - η ^ 2 * u) (p ω) (F ω) H)
        (-η ^ 2 * highRawObservableVarianceDerivative n a (v - η ^ 2 * u) (p ω) (F ω) H) u :=
      by
        let L := fun u' z =>
          H (encodeDesignResponse a z) * highRawSampleLikelihood n a (v - η ^ 2 * u') (p ω) (F ω) z
        let L' := fun u' z =>
          H (encodeDesignResponse a z) * (-η ^ 2 *
            highRawSampleVarianceDerivative n a (v - η ^ 2 * u') (p ω) (F ω) z)
        have hLM u' : Measurable (L u') := by
          have hj : Measurable (Function.uncurry fun ω z =>
              highRawSampleLikelihood n a _ (p ω) (F ω) z) :=
            highRawSampleLikelihood_joint_measurable n a (v - η ^ 2 * u') p F hp hF
          exact (hH.comp (encodeDesignResponse_measurable a)).mul hj.of_uncurry_left
        have hL'M u' : Measurable (L' u') := by
          have hj : Measurable (Function.uncurry fun ω z =>
              highRawSampleVarianceDerivative n a _ (p ω) (F ω) z) :=
            highRawSampleVarianceDerivative_joint_measurable n a (v - η ^ 2 * u') p F hp hF
          have hw : Measurable fun z => highRawSampleVarianceDerivative n a _ _ (F ω) z :=
            hj.of_uncurry_left
          exact (hH.comp (encodeDesignResponse_measurable a)).mul (by fun_prop)
        have hi : Integrable (L u) (highSampleReference d n) := by
          apply Integrable.of_bound (by fun_prop) _
          exact Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hHb _) (highRawSampleLikelihood_abs_le n a _ P
              hP _ _ (hpb ω) ha.ne' (by grind) z) (abs_nonneg _) hB
        have hb u' (hu' : u' ∈ Ioo 0 T) z :
            ‖L' u' z‖ ≤ B * (η ^ 2 * (P ^ n * (n / a ^ 2))) := by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg η)]
          exact mul_le_mul (hHb _) (mul_le_mul_of_nonneg_left
            (highRawSampleVarianceDerivative_abs_le n a _ P ha hP
              _ _ (hpb ω) (by grind) z) (sq_nonneg η)) (by positivity) hB
        apply ((hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (bound := fun _ => B * η ^ 2 * P ^ n * n / a ^ 2)
           (Ioo_mem_nhds hu.1 hu.2)
          (Eventually.of_forall (by fun_prop)) hi
          (hL'M u).aestronglyMeasurable
          (Eventually.of_forall (by grind))
          (integrable_const _)
          (Eventually.of_forall fun z u' _ =>
            (highRawSampleLikelihood_hasDerivAt_path n a v η u' _ _ z).const_mul
              _)).2).congr_deriv
        change ∫ z, L' u z ∂highSampleReference d n =
          -η ^ 2 * ∫ z, H _ *
            highRawSampleVarianceDerivative n a _ _ _ z ∂highSampleReference d n
        rw [← integral_const_mul]
        grind
    simpa only [G', integral_const_mul] using historyMarkedPrior_observable_product_rule dependent hrefl hsymm Δ hΔ hlabels
      T Ba t ht htT hBa π activation hactivation habound hsmall G G' hGM hG'M M M' hM hM' hGb hG'b hGD
  have hd := historyMarkedPrior_rawObservable_hasDerivAt
                   _
    (abs_nonneg _) hpb
  apply (hd.const_mul (massPowerNormalizer (historyMarkedPrior dependent Δ 0 π activation)
    (fun ω => highRawDensityMass (p ω)) n)⁻¹).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht htT] with u hu
  exact historyMarkedPrior_tiltedObservable_eq_raw dependent hrefl hsymm Δ hΔ hlabels T Ba hBa
    π activation hactivation hcenter habound hsmall n a v η aRaw bRaw ha haRaw p F hp hF hraw hq hmass
    H hH B hB hHb u (by grind)

theorem historyMarkedPrior_tiltedObservable_exists_lipschitz (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ) (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    (T Ba) (hBa : 0 ≤ Ba)
     [MeasurableSpace E] [StandardBorelSpace E]
    (π) [IsProbabilityMeasure π] (activation) (hactivation : Measurable activation)
    (hcenter : ∫ e, activation e ∂π = 0) (habound : ∀ e, |activation e| ≤ Ba)
    (hsmall : T * Ba / historyReferenceRho Δ ≤ 1 / (2 + 8 * Δ ^ 2))
     (n a v η aRaw bRaw) (ha : 0 < a) (haRaw : 0 < aRaw)
    (p F : HistoryMarked dependent E → Covariate d → ℝ)
    (hp hF)
    (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw)
    (hq : ∀ u ∈ Icc 0 T, ∀ ω x y, 0 ≤ ternaryMass a (F ω x) (v - η ^ 2 * u) y)
    (hmass : ∀ u ∈ Icc 0 T,
      (historyMarkedPrior dependent Δ u π activation).map (fun ω => highRawDensityMass (p ω)) =
      (historyMarkedPrior dependent Δ 0 π activation).map fun ω => highRawDensityMass (p ω))
    (H) (hH : Measurable H)
    (B) (hB : 0 ≤ B) (hHb : ∀ z, |H z| ≤ B)
    : ∃ K, LipschitzOnWith K
      (fun u => highTiltedObservableMean (historyMarkedPrior dependent Δ u π activation)
        n a (v - η ^ 2 * u) p F hp hF H) (Icc 0 T) := by
  have hpb ω x : |p ω x| ≤ |bRaw| := by
    grind
  have historyMarkedPrior_rawObservable_exists_lipschitz (P) (hP : 0 ≤ P) (hpb : ∀ ω x, |p ω x| ≤ P) : ∃ K, LipschitzOnWith K
    (fun u => ∫ ω, highRawObservable n a (v - η ^ 2 * u) (p ω) (F ω) H
      ∂historyMarkedPrior dependent Δ u π activation) (Icc 0 T) := by
    have hGM u := highRawObservable_measurable n a (v - η ^ 2 * u) p F hp hF H hH
    have hGb u (hu : u ∈ Icc 0 T) ω :=
      highRawObservable_abs_le n a (v - η ^ 2 * u) P B hP hB _ (F ω) (hpb ω) ha.ne' (by grind) H hHb
    have hGlip ω : LipschitzOnWith
        ⟨B * (η ^ 2 * (P ^ n * (n / a ^ 2))) * (highSampleReference d n).real Set.univ, by positivity⟩
        (fun u => highRawObservable n a (v - η ^ 2 * u) (p ω) (F ω) H) (Icc 0 T) :=
      by
        let c := B * (η ^ 2 * (P ^ n * (n / a ^ 2)))
        let L := fun u z =>
          H (encodeDesignResponse a z) * highRawSampleLikelihood n a (v - η ^ 2 * u) (p ω) (F ω) z
        have hLM u : Measurable (L u) := by
          have hj : Measurable (Function.uncurry fun ω z =>
              highRawSampleLikelihood n a _ (p ω) (F ω) z) :=
            highRawSampleLikelihood_joint_measurable n a (v - η ^ 2 * u) p F hp hF
          exact (hH.comp (encodeDesignResponse_measurable a)).mul hj.of_uncurry_left
        have hi u (hu : u ∈ Icc 0 T) : Integrable (L u) (highSampleReference d n) := by
          apply Integrable.of_bound (by fun_prop) _
          exact Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hHb _) (highRawSampleLikelihood_abs_le n a _ P hP
              _ _ (hpb ω) ha.ne' (by grind) z) (abs_nonneg _) hB
        have hl z :
            LipschitzOnWith ⟨c, by positivity⟩ (fun u => L u z) (Icc 0 T) := by
          apply (convex_Icc _ T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
            fun u _ => ((highRawSampleLikelihood_hasDerivAt_path n a v η u _ _ z).const_mul
              _).hasDerivWithinAt
          intro u hu
          change ‖H _ * (-η ^ 2 *
            highRawSampleVarianceDerivative n a _ _ _ z)‖ ≤ c
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg η)]
          exact mul_le_mul (hHb _) (mul_le_mul_of_nonneg_left
            (highRawSampleVarianceDerivative_abs_le n a _ P ha hP
              _ _ (hpb ω) (by grind) z) (sq_nonneg η)) (by positivity) hB
        apply LipschitzOnWith.of_dist_le_mul
        intro u hu v hv
        change dist (∫ z, L u z ∂highSampleReference d n) (∫ z, L v z ∂highSampleReference d n) ≤
          c * (highSampleReference d n).real Set.univ * dist u v
        rw [dist_eq_norm, ← integral_sub (by fun_prop) (by fun_prop)]
        have hb : ∀ᵐ z ∂highSampleReference d n, ‖L u z - L v z‖ ≤ c * dist u v :=
          Eventually.of_forall fun z => by
            exact (hl z).dist_le_mul u hu v hv
        exact (norm_integral_le_of_norm_le_const hb).trans_eq (by ring)
    exact ⟨_, historyMarkedPrior_variable_observable_lipschitz dependent hrefl hsymm Δ hΔ hlabels
      T Ba hBa π activation hactivation habound hsmall (fun u ω => highRawObservable n a (v - η ^ 2 * u) (p ω) (F ω) H) hGM (B * P ^ n * (highSampleReference d n).real Set.univ) (by positivity) hGb ⟨B * (η ^ 2 * (P ^ n * (n / a ^ 2))) * (highSampleReference d n).real Set.univ, by positivity⟩ hGlip⟩
  obtain ⟨K, hK⟩ := historyMarkedPrior_rawObservable_exists_lipschitz
                _ (abs_nonneg _)
        hpb
  let c := (massPowerNormalizer (historyMarkedPrior dependent Δ 0 π activation)
    (fun ω => highRawDensityMass (p ω)) n)⁻¹
  use ⟨|c| * K, by positivity⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu w hw
  rw [historyMarkedPrior_tiltedObservable_eq_raw dependent hrefl hsymm Δ hΔ hlabels T Ba hBa
    π activation hactivation hcenter habound hsmall n a v η aRaw bRaw ha haRaw p F hp hF hraw hq hmass
    H hH B hB hHb u hu,
    historyMarkedPrior_tiltedObservable_eq_raw dependent hrefl hsymm Δ hΔ hlabels T Ba hBa
    π activation hactivation hcenter habound hsmall n a v η aRaw bRaw ha haRaw p F hp hF hraw hq hmass
    H hH B hB hHb w hw]
  change dist _ _ ≤ |c| * K * dist u w
  rw [Real.dist_eq, ← mul_sub, abs_mul]
  have hh := hK.dist_le_mul u hu w hw
  rw [Real.dist_eq] at hh
  simpa only [mul_assoc] using by gcongr
end

section
variable {J : Type*} [Fintype J] [LinearOrder J]

/-- Activation-weighted raw likelihood after the actual canonical marked append. -/
def highAppendLikelihoodAction [MeasurableSpace E]
    (dependent : J → J → Prop) (hsymm)
    (π : Measure E) (activation : E → ℝ) (n a V)
    (p F : HistoryMarked dependent E → Covariate d → ℝ) (j ω z) :=
  ∫ e, activation e * highRawSampleLikelihood n a V
    (p (historyMarkedAppend dependent hsymm j (ω,e)))
    (F (historyMarkedAppend dependent hsymm j (ω,e))) z ∂π

theorem highAppendLikelihoodAction_measurable [MeasurableSpace E]
    [StandardBorelSpace E]
    (dependent : J → J → Prop) (hsymm π) [SFinite π] (activation) (ha : Measurable activation) (n a V p F)
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F)) (j) :
    Measurable fun z : HistoryMarked dependent E × (Fin n → Covariate d) × (Fin n → Fin 3) =>
      highAppendLikelihoodAction dependent hsymm π activation n a V p F j z.1 z.2 := by
  have hcoord : Measurable fun z :
      (HistoryMarked dependent E × (Fin n → Covariate d) × (Fin n → Fin 3)) × E =>
      (historyMarkedAppend dependent hsymm j (z.1.1,z.2),z.1.2) :=
    ((historyMarkedAppend_measurable dependent hsymm j).comp
      (by fun_prop)).prodMk
      (measurable_snd.comp measurable_fst)
  exact ((ha.comp measurable_snd).mul
      ((highRawSampleLikelihood_joint_measurable n a V p F hp hF).comp hcoord)).stronglyMeasurable.integral_prod_right'.measurable

theorem highAppendLikelihoodAction_abs_le [MeasurableSpace E]
    (π) [IsProbabilityMeasure π]
    (dependent hsymm activation Ba) (hBa : 0 ≤ Ba) (habound : ∀ e, |activation e| ≤ Ba)
    (n a V P) (hP : 0 ≤ P) (ha : a ≠ 0)
    (p F)
    (hp : ∀ ω x, |p ω x| ≤ P) (hq : ∀ ω x y, 0 ≤ ternaryMass a (F ω x) V y)
    (j : J) (ω : HistoryMarked dependent E) (z : (Fin n → Covariate d) × (Fin n → Fin 3)) :
    |highAppendLikelihoodAction dependent hsymm π activation n a V p F j ω z| ≤ Ba * P^n := by
  rw [highAppendLikelihoodAction]
  have hb : ∀ e, ‖activation e * highRawSampleLikelihood n a V
      (p (historyMarkedAppend dependent hsymm j (ω,e)))
      (F (historyMarkedAppend dependent hsymm j (ω,e))) z‖ ≤ Ba * P^n := by
    intro e
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (habound e) (highRawSampleLikelihood_abs_le n a V P hP
      _
      _
      (hp _) ha (hq _) z) (abs_nonneg _) hBa
  simpa using norm_integral_le_of_norm_le_const (μ := π) (Eventually.of_forall hb)

end

section
variable {J : Type*} [Fintype J] [LinearOrder J]

def highHistoryLikelihoodDerivative [MeasurableSpace E]
    (dependent : J → J → Prop) (hsymm π activation n a V η p F)
    (ω : HistoryMarked dependent E) (z : (Fin n → Covariate d) × (Fin n → Fin 3)) :=
  ∑ j, highAppendLikelihoodAction dependent hsymm π activation n a V p F j ω z -
    η^2 * highRawSampleVarianceDerivative n a V (p ω) (F ω) z

/-- A true score: the actual derivative numerator divided by the raw likelihood. -/
def highHistoryLikelihoodScore [MeasurableSpace E]
    (dependent : J → J → Prop) (hsymm π activation n a V η p F)
    (ω : HistoryMarked dependent E) (z : (Fin n → Covariate d) × (Fin n → Fin 3)) :=
  highHistoryLikelihoodDerivative dependent hsymm π activation n a V η p F ω z /
    highRawSampleLikelihood n a V (p ω) (F ω) z

theorem highHistoryLikelihoodDerivative_measurable [MeasurableSpace E]
    [StandardBorelSpace E]
    (dependent : J → J → Prop) (hsymm π) [SFinite π] (activation) (ham : Measurable activation)
    (n a V η p F)
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F)) :
    Measurable fun z : HistoryMarked dependent E × (Fin n → Covariate d) × (Fin n → Fin 3) =>
      highHistoryLikelihoodDerivative dependent hsymm π activation n a V η p F z.1 z.2 := (Finset.measurable_sum _ fun j _ =>
    highAppendLikelihoodAction_measurable dependent hsymm π activation ham n a V p F hp hF j).sub
      ((highRawSampleVarianceDerivative_joint_measurable n a V p F hp hF).const_mul _)

theorem highRawSampleLikelihood_pos {Ω : Type*} (n a V)
    (p F : Ω → Covariate d → ℝ) (hp : ∀ ω x, 0 < p ω x)
    (hq : ∀ ω x y, 0 < ternaryMass a (F ω x) V y)
    (ω z) :
    0 < highRawSampleLikelihood n a V (p ω) (F ω) z :=
  Finset.prod_pos (by simp_all)

/-- Integrability and Fubini for the actual score numerator derive from
bounded primitive likelihoods, including all reset states. -/
theorem highHistoryLikelihoodDerivative_observable [MeasurableSpace E]
    [StandardBorelSpace E] (π) [IsProbabilityMeasure π]
    (dependent : J → J → Prop) (hsymm)
    (ν : Measure (HistoryMarked dependent E)) [IsProbabilityMeasure ν]
    (activation) (ham : Measurable activation)
    (Ba) (hBa : 0 ≤ Ba) (habound : ∀ e, |activation e| ≤ Ba)
    (n a V η P B) (hP : 0 ≤ P) (hB : 0 ≤ B) (ha : 0 < a)
    (p F)
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F))
    (hpb : ∀ ω x, |p ω x| ≤ P) (hq : ∀ ω x y, 0 ≤ ternaryMass a (F ω x) V y)
    (H) (hH : Measurable H) (hHb : ∀ z, |H z| ≤ B) :
    ∫ z : HistoryMarked dependent E × (Fin n → Covariate d) × (Fin n → Fin 3),
      H (encodeDesignResponse a z.2) *
        highHistoryLikelihoodDerivative dependent hsymm π activation n a V η p F z.1 z.2
      ∂ν.prod (highSampleReference d n) =
      -η^2 * ∫ ω, highRawObservableVarianceDerivative n a V (p ω) (F ω) H ∂ν +
        ∑ j, ∫ z : HistoryMarked dependent E × E,
          highRawObservable n a V (p (historyMarkedAppend dependent hsymm j z))
            (F (historyMarkedAppend dependent hsymm j z)) H * activation z.2 ∂ν.prod π := by
  let Q := HistoryMarked dependent E × (Fin n → Covariate d) × (Fin n → Fin 3)
  let μ := ν.prod (highSampleReference d n)
  let test : Q → ℝ := fun z => H (encodeDesignResponse a z.2)
  let A : J → Q → ℝ := fun j z =>
    highAppendLikelihoodAction dependent hsymm π activation n a V p F j z.1 z.2
  let D : Q → ℝ := fun z => highRawSampleVarianceDerivative n a V (p z.1) (F z.1) z.2
  have htest : Measurable test := (hH.comp (encodeDesignResponse_measurable a)).comp measurable_snd
  have hiA j : Integrable (fun z => test z * A j z) μ := by
    apply Integrable.of_bound (htest.mul
      (highAppendLikelihoodAction_measurable dependent hsymm π activation ham n a V p F hp hF j)).aestronglyMeasurable
      _
    exact Eventually.of_forall fun z => by
      change ‖H _ *
        highAppendLikelihoodAction dependent hsymm π activation n a V p F j z.1 z.2‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hHb _) (highAppendLikelihoodAction_abs_le π dependent hsymm activation Ba hBa
        habound n a V P hP ha.ne' p F hpb hq j z.1 z.2) (abs_nonneg _) hB
  have hiD : Integrable (fun z => test z * D z) μ := by
    apply Integrable.of_bound (htest.mul
      (highRawSampleVarianceDerivative_joint_measurable n a V p F hp hF)).aestronglyMeasurable
      _
    exact Eventually.of_forall fun z => by
      change ‖H _ * highRawSampleVarianceDerivative n a V _ _ z.2‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hHb _) (highRawSampleVarianceDerivative_abs_le n a V P ha hP _ _ (hpb _) (hq _) z.2)
        (abs_nonneg _) hB
  have heD : ∫ z, test z * D z ∂μ =
      ∫ ω, highRawObservableVarianceDerivative n a V (p ω) (F ω) H ∂ν := MeasureTheory.integral_prod _ hiD
  calc
    _ = ∫ z, ∑ j, test z * A j z - η^2 * (test z * D z) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        dsimp [highHistoryLikelihoodDerivative]
        rw [mul_sub, Finset.mul_sum]
        ring
    _ = _ := by
      rw [integral_sub (by fun_prop) (hiD.const_mul _),
        integral_finsetSum _ (by fun_prop), integral_const_mul]
    _ = _ := by
      rw [heD]
      have heA j : ∫ z : HistoryMarked dependent E × E, highRawObservable n a V
          (p (historyMarkedAppend dependent hsymm j z))
          (F (historyMarkedAppend dependent hsymm j z)) H * activation z.2 ∂ν.prod π =
        ∫ z : HistoryMarked dependent E × (Fin n → Covariate d) × (Fin n → Fin 3),
          H (encodeDesignResponse a z.2) *
            highAppendLikelihoodAction dependent hsymm π activation n a V p F j z.1 z.2
              ∂ν.prod (highSampleReference d n) := by
        have hg := (highRawObservable_measurable n a V p F hp hF H hH).comp
          (historyMarkedAppend_measurable dependent hsymm j)
        have hi : Integrable (fun z => highRawObservable n a V
            (p (historyMarkedAppend dependent hsymm j z))
            (F (historyMarkedAppend dependent hsymm j z)) H * activation z.2) (ν.prod π) := by
          apply Integrable.of_bound (hg.mul (ham.comp measurable_snd)).aestronglyMeasurable
            _
          exact Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
            exact mul_le_mul (highRawObservable_abs_le n a V P B hP hB _ _ (hpb _) ha.ne' (hq _) H hHb)
              (habound _) (abs_nonneg _) (by positivity)
        have hi' : Integrable (fun z : HistoryMarked dependent E × ((Fin n → Covariate d) × (Fin n → Fin 3)) =>
            H (encodeDesignResponse a z.2) *
              highAppendLikelihoodAction dependent hsymm π activation n a V p F j z.1 z.2)
            (ν.prod (highSampleReference d n)) := by
          apply Integrable.of_bound
            (((hH.comp (encodeDesignResponse_measurable a)).comp measurable_snd).mul
              (highAppendLikelihoodAction_measurable dependent hsymm π activation ham n a V p F hp hF j)).aestronglyMeasurable
            _
          exact Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
            exact mul_le_mul (hHb _) (highAppendLikelihoodAction_abs_le π dependent hsymm activation Ba hBa
              habound n a V P hP ha.ne' p F hpb hq j z.1 z.2) (abs_nonneg _) hB
        rw [MeasureTheory.integral_prod _ hi, MeasureTheory.integral_prod _ hi']
        apply integral_congr_ae
        exact Eventually.of_forall fun ω => by
          have he : ∫ e, activation e * highRawObservable n a V
              (p (historyMarkedAppend dependent hsymm j (ω,e)))
              (F (historyMarkedAppend dependent hsymm j (ω,e))) H ∂π =
            ∫ z, H (encodeDesignResponse a z) *
              highAppendLikelihoodAction dependent hsymm π activation n a V p F j ω z
                ∂highSampleReference d n := by
            have hcoord : Measurable fun z : E × (Fin n → Covariate d) × (Fin n → Fin 3) =>
                (historyMarkedAppend dependent hsymm j (ω,z.1),z.2) :=
              ((historyMarkedAppend_measurable dependent hsymm j).comp
                (measurable_const.prodMk measurable_fst)).prodMk measurable_snd
            have hM : Measurable fun z : E × (Fin n → Covariate d) × (Fin n → Fin 3) =>
                activation z.1 * (H _ * highRawSampleLikelihood n a V
                  _
                  _ z.2) :=
              (ham.comp measurable_fst).mul
                (((hH.comp (encodeDesignResponse_measurable a)).comp measurable_snd).mul
                  ((highRawSampleLikelihood_joint_measurable n a V p F hp hF).comp hcoord))
            calc
              _ = _ := by
                simp_rw [highRawObservable, integral_const_mul]
              _ = ∫ z, ∫ e, activation e * (H (encodeDesignResponse a z) * highRawSampleLikelihood n a V
                  (p (historyMarkedAppend dependent hsymm j (ω,e)))
                  (F (historyMarkedAppend dependent hsymm j (ω,e))) z) ∂π ∂highSampleReference d n :=
                integral_integral_swap (by
              apply Integrable.of_bound hM.aestronglyMeasurable _
              exact Eventually.of_forall fun z => by
                rw [Real.norm_eq_abs, abs_mul, abs_mul]
                exact mul_le_mul (habound _) (mul_le_mul (hHb _) (highRawSampleLikelihood_abs_le n a V P hP
                  _ _ (hpb _) ha.ne' (hq _) z.2) (abs_nonneg _) hB) (by positivity) hBa)
              _ = _ := by
                apply integral_congr_ae
                exact Eventually.of_forall fun z => by
                  dsimp
                  rw [highAppendLikelihoodAction, ← integral_const_mul]
                  grind
          grind
      have hs : ∑ j, ∫ z, test z * A j z ∂μ =
          ∑ j, ∫ z : HistoryMarked dependent E × E,
            highRawObservable n a V (p (historyMarkedAppend dependent hsymm j z))
              (F (historyMarkedAppend dependent hsymm j z)) H * activation z.2 ∂ν.prod π := by
        congr! with j
        exact (heA j).symm
      linarith

theorem highHistoryLikelihoodDerivative_abs_le [MeasurableSpace E]
    (π) [IsProbabilityMeasure π]
    (dependent : J → J → Prop) (hsymm activation Ba) (hBa : 0 ≤ Ba) (habound : ∀ e, |activation e| ≤ Ba)
    (n a V η P) (hP : 0 ≤ P) (ha : 0 < a)
    (p F)
    (hpb : ∀ ω x, |p ω x| ≤ P) (hq : ∀ ω x y, 0 ≤ ternaryMass a (F ω x) V y)
    (ω : HistoryMarked dependent E) (z : (Fin n → Covariate d) × (Fin n → Fin 3)) :
    |highHistoryLikelihoodDerivative dependent hsymm π activation n a V η p F ω z| ≤
      Fintype.card J * (Ba * P^n) + η^2 * (P^n * (n/a^2)) := by
  unfold highHistoryLikelihoodDerivative
  calc
    _ ≤ |∑ j, highAppendLikelihoodAction dependent hsymm π activation n a V p F j ω z| +
        |η^2 * highRawSampleVarianceDerivative n a V (p ω) (F ω) z| := by
      grind
    _ ≤ _ := by
      apply add_le_add
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        exact (Finset.sum_le_sum fun j _ =>
            highAppendLikelihoodAction_abs_le π dependent hsymm activation Ba hBa habound n a V P hP
              ha.ne' p F hpb hq j ω z).trans_eq (by simp)
      · rw [abs_mul, abs_of_nonneg (sq_nonneg η)]
        exact mul_le_mul_of_nonneg_left (highRawSampleVarianceDerivative_abs_le n a V P ha hP
          _ _ (hpb ω) (hq ω) z) (sq_nonneg η)
end

section
attribute [local instance] Classical.propDecidable
theorem highMarkedLocalScore_sum_of_partition
    [Fintype J] [Fintype ι] [DecidableEq ι] [MeasurableSpace E]
    (π : J → Measure E) (activation : J → E → ℝ) (a V η p) (pReset : J → E → Fin n → ℝ)
    (cReset : J → E → ι → ℝ) (g w : J → Fin n → ℝ)
    (φ : J → Fin n → ι → ℝ) (c : J → ι → ℝ) (f)
    (hreg : ∀ j, coefficientRegression η (g j) (w j) (φ j) (c j) = f)
    (hpartition : ∀ i, ∑ j, w j i^2 = 1) (y) :
    ∑ j, highMarkedLocalScore (π j) (activation j) a V η p (pReset j)
      (cReset j) (g j) (w j) (φ j) (c j) y =
    (∑ j, highMarkedResponseAction (π j) (activation j) a V η
      (pReset j) (cReset j) (g j) (w j) (φ j) y -
      η^2*(∏ i, p i)*∑ i, ternaryVarianceDerivative a (y i)*
        ∏ l ∈ Finset.univ.erase i, ternaryMass a (f l) V (y l)) /
      ((∏ i, p i)*∏ i, ternaryMass a (f i) V (y i)) := by
  unfold highMarkedLocalScore highResponseProduct highResponseVarianceTerm
  simp_rw [hreg]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  congr 2
  calc
    _ =
      η^2*(∏ i, p i)*∑ j, ∑ i, w j i^2 *
        (ternaryVarianceDerivative a _*∏ l ∈ Finset.univ.erase i,
          ternaryMass a _ V _) := by rw [Finset.mul_sum]
    _ = _ := by rw [Finset.sum_comm]
    _ = _ := by
      congr! with i
      rw [← Finset.sum_mul, hpartition, one_mul]

lemma highLocalFieldWithout_update (d k D) [NeZero k] (η c j u x) :
    highLocalFieldWithout d k D η (Function.update c j u) j x =
      highLocalFieldWithout d k D η c j x := by
  unfold highLocalFieldWithout
  apply congrArg _
  apply Finset.sum_congr rfl
  grind

section ActualSource
variable {d k D : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
  [∀ i, MeasurableSpace (E i)] [NeZero k] [LinearOrder (HighWindowLabels d k)]
  (C : ModelConstants d) (R : HighUnionRowData d k D I E)

lemma highUnionSourceRegression_append (n) (hk : 4 ≤ k) (η j h e) (x : Fin n → Covariate d) :
    coefficientRegression η
      (fun i => highLocalFieldWithout d k D η (highUnionSourceState C R h).2 j (x i))
      (fun i => highPeriodicTensor d k j (x i))
      (fun i => highLocalFrameFeature k j (x i))
      (highUnionResponseReset R e ((highUnionSourceState C R h).2 j)) =
      fun i => highUnionSourceRegression C R η
        (historyMarkedAppend _
          (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h) j (h,e)) (x i) := by
  simpa [highUnionSourceRegression, (by
    rw [highUnionSourceState_append R C j h e]
    rfl : (highUnionSourceState C R (historyMarkedAppend
    _
    (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h) j (h,e))).2 =
    Function.update (highUnionSourceState C R h).2 j
      (highUnionResponseReset R e ((highUnionSourceState C R h).2 j)))] using (by
    have h' := highFrameField_coefficientRegression d k D n hk η (Function.update ((highUnionSourceState C R h).2) j (highUnionResponseReset R e ((highUnionSourceState C R h).2 j))) j x
    grind [highLocalFieldWithout_update])

/-- The true local score, evaluated on the actual canonical history and
its actual appended reset states. -/
def highUnionSourceLocalScore (n a V η h x j y) :=
  highFrameMarkedScore d k D n
    (fun _ => highUnionLaw R (highCenterMix C))
    (fun _ => highUnionActivation R (highCenterMix C)) a V η
    (fun i => highUnionSourceDensity C R h (x i))
    (fun l e i => highUnionSourceDensity C R
      (historyMarkedAppend _
        (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h) l (h,e)) (x i))
    (fun l e => highUnionResponseReset R e ((highUnionSourceState C R h).2 l))
    (highUnionSourceState C R h).2 x j y

/-- The global append/heat likelihood score is exactly the sum of the
true local window scores. This uses the actual reset recursion and exact
squared partition, with no statistical energy premise. -/
theorem highUnionSourceLikelihoodScore_eq_sum (n) (hk : 4 ≤ k) (a V η h x y) :
    highHistoryLikelihoodScore _
      (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h)
      (highUnionLaw R (highCenterMix C)) (highUnionActivation R (highCenterMix C))
      n a V η (highUnionSourceDensity C R) (highUnionSourceRegression C R η) h (x,y) =
      ∑ j, highUnionSourceLocalScore C R n a V η h x j y := by
  simp [highUnionSourceLocalScore, highFrameMarkedScore]
  rw [highMarkedLocalScore_sum_of_partition
    (hreg := fun j => highFrameField_coefficientRegression d k D n hk η
      _ j x)
    (hpartition := fun i => (by
      simp [highPeriodicTensor, ← Finset.prod_pow]
      rw [← Fintype.prod_sum fun i' j => highPeriodicWindow k j _ ^ 2]
      simp [highPeriodicWindow_sq_partition k (by omega)]))]
  unfold highHistoryLikelihoodScore highHistoryLikelihoodDerivative
  have highUnionSourceAppendLikelihoodAction_eq_responseAction (j h x y) : highAppendLikelihoodAction _
    (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h)
    (highUnionLaw R (highCenterMix C)) (highUnionActivation R (highCenterMix C))
    n a V (highUnionSourceDensity C R) (highUnionSourceRegression C R η) j h (x,y) =
  highMarkedResponseAction (highUnionLaw R (highCenterMix C))
    (highUnionActivation R (highCenterMix C)) a V η
    (fun e i => highUnionSourceDensity C R
      (historyMarkedAppend _
        (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h) j (h,e)) (x i))
    (fun e => highUnionResponseReset R e ((highUnionSourceState C R h).2 j))
    (fun i => highLocalFieldWithout d k D η (highUnionSourceState C R h).2 j (x i))
    (fun i => highPeriodicTensor d k j (x i))
    (fun i => highLocalFrameFeature k j (x i)) y := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun e => by
      dsimp
      unfold highRawSampleLikelihood
      rw [Finset.prod_mul_distrib]
      unfold highResponseProduct
      rw [highUnionSourceRegression_append C R n hk η j h e x]
      ring
  simp_rw [highUnionSourceAppendLikelihoodAction_eq_responseAction]
  unfold highRawSampleLikelihood highRawSampleVarianceDerivative highUnionSourceRegression
  rw [Finset.prod_mul_distrib]
  grind

end ActualSource

end

section
variable {E : Type*} [MeasurableSpace E]

end

section
variable {E : Type*} [MeasurableSpace E] [Nonempty E]

end

section
variable {J I E : Type*} [Fintype J] [Fintype I] [MeasurableSpace E]

/-- Reconstruct each actual occurrence mark from the independent vector for its true label.
Unused coordinates give a harmless redundant realization of independent finite label blocks. -/
def labelBlockReconstruct (labels : I → J) (blocks : J → I → E) : I → E :=
  fun i => blocks (labels i) i

omit [Fintype J] [Fintype I] in
/-- The actual label-block reconstruction is jointly measurable. -/
theorem labelBlockReconstruct_measurable (labels : I → J) :
    Measurable (labelBlockReconstruct labels (E := E)) := by
  apply measurable_pi_iff.2
  intro i
  exact (measurable_pi_apply i).comp (by fun_prop)

end

section
variable {J E : Type*} [Fintype J] [MeasurableSpace E] [Nonempty E]

/-- The genuine bounded-differences bound is independent of the chosen finite enumeration. -/
theorem fintype_product_centered_mgf_le [DecidableEq J] (π)
    [∀ j, IsProbabilityMeasure (π j)]
    (F : (J → E) → ℝ) (hF : Measurable F) (R c) (hc : 0 ≤ c)
    (hbound : ∀ x, |F x| ≤ R)
    (hosc : ∀ j x y, |F (Function.update x j y) - F x| ≤ c) (u) :
    ∫ x, Real.exp (u * (F x - ∫ y, F y ∂Measure.pi π)) ∂Measure.pi π ≤
      Real.exp (Fintype.card J * u ^ 2 * c ^ 2 / 8) := by
  classical
  let f := (Fintype.equivFin J).symm
  let e := MeasurableEquiv.piCongrLeft (fun _ => E) f
  have hp : MeasurePreserving e (Measure.pi fun i => π (f i)) _ :=
    measurePreserving_piCongrLeft π f
  have he : ∀ x i y,
      e (Function.update x i y) = Function.update (e x) (f i) y := by
    intro x i y
    funext j
    obtain ⟨k, rfl⟩ := f.surjective j
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    by_cases hk : k = i
    · grind
    · rw [Function.update_of_ne hk, Function.update_of_ne (by simp_all)]
      exact (MeasurableEquiv.piCongrLeft_apply_apply f (β := fun _ => E) x k).symm
  let G := F ∘ e
  have product_centered_mgf_le (n π) [∀ i, IsProbabilityMeasure (π i)] (F : (Fin n → E) → ℝ) (hF : Measurable F) (hbound : ∀ x, |F x| ≤ R) (hosc : ∀ i x y, |F (Function.update x i y) - F x| ≤ c) : ∫ x, Real.exp (u * (F x - ∫ y, F y ∂Measure.pi π)) ∂Measure.pi π ≤
    Real.exp (n * u ^ 2 * c ^ 2 / 8) := by
    have hh : ∫ x, Real.exp (u * F x) ∂Measure.pi π ≤
      Real.exp (u * ∫ x, F x ∂Measure.pi π) * Real.exp (n * u ^ 2 * c ^ 2 / 8) := by
      induction n with
      | zero =>
        have hf : F = fun _ => F Fin.elim0 := by funext x; congr 1; exact Subsingleton.elim _ _
        rw [hf]
        simp
      | succ n ih =>
        let ν := π (Fin.last n)
        let μ := Measure.pi fun i : Fin n => π i.castSucc
        let e := historyFiniteMarkAppendEquiv n (E := E)
        have hp : MeasurePreserving (historyFiniteMarkAppendEquiv n (E := E))
          ((π (Fin.last n)).prod (Measure.pi (fun i : Fin n => π i.castSucc))) (Measure.pi π) := by
          simpa [historyFiniteMarkAppendEquiv] using
            (measurePreserving_piFinSuccAbove π (Fin.last n)).symm _
        let H := fun p => F (e p)
        have hH := hF.comp e.measurable
        let G := fun x => ∫ y, H (y, x) ∂ν
        have hG : Measurable G := hH.stronglyMeasurable.integral_prod_left'.measurable
        have hXi : ∀ x, Integrable (fun y => H (y, x)) ν := by
          intro x
          apply Integrable.of_bound (hH.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable R
          exact Eventually.of_forall fun y => by simpa using by grind
        have hGb : ∀ x, |G x| ≤ R := by
          intro x
          simpa using
            norm_integral_le_of_norm_le_const (μ := ν) (f := fun y => H _)
              (Eventually.of_forall fun y => by simpa using by grind)
        have finiteMarkAppend_eq_snoc (fresh : E) (marks : Fin n → E) : historyFiniteMarkAppendEquiv n (fresh, marks) = Fin.snoc marks fresh := by
          funext i
          refine Fin.lastCases ?_ (fun k => ?_) i
          all_goals simp
        have hXo : ∀ x y z, |H (y, x) - H (z, x)| ≤ c := by
          intro x y z
          simpa [H, e, finiteMarkAppend_eq_snoc, Fin.update_snoc_last] using
            hosc (Fin.last n) (Fin.snoc x z) y
        have hmean : ∫ x, F x ∂Measure.pi π = ∫ x, G x ∂μ := by
          rw [← hp.integral_comp' F, integral_prod_symm H (Integrable.of_bound hH.aestronglyMeasurable R
          (Eventually.of_forall fun p => by simpa using by grind))]
        have hEi : Integrable (fun p => Real.exp (u * H p)) (ν.prod μ) := by
          apply Integrable.of_bound (Real.measurable_exp.comp (measurable_const.mul hH)).aestronglyMeasurable
            (Real.exp (|u| * R))
          apply Eventually.of_forall
          intro p
          simpa using (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbound (e p)) (abs_nonneg u))
        have hEGi : Integrable (fun x => Real.exp (u * G x)) μ := by
          apply Integrable.of_bound (Real.measurable_exp.comp (measurable_const.mul hG)).aestronglyMeasurable
            (Real.exp (|u| * R))
          apply Eventually.of_forall
          intro x
          simpa using (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hGb x) (abs_nonneg u))
        rw [← hp.integral_comp' _, integral_prod_symm _ hEi, hmean]
        have exp_integral_le_of_oscillation (X) (hX : Measurable X) (hbound : ∀ e, |X e| ≤ R) (hosc : ∀ e f, |X e - X f| ≤ c) : ∫ e, Real.exp (u * X e) ∂ν ≤
          Real.exp (u * ∫ e, X e ∂ν) * Real.exp (u ^ 2 * c ^ 2 / 8) := by
          have hh : ∫ e, Real.exp (u * (X e - ∫ f, X f ∂ν)) ∂ν ≤ Real.exp (u ^ 2 * c ^ 2 / 8) := by
            let S := Set.range X
            have hne := Set.range_nonempty X
            have hbelow : BddBelow S := ⟨-R, by rintro z ⟨e, rfl⟩; grind⟩
            have habove : BddAbove S := ⟨R, by rintro z ⟨e, rfl⟩; grind⟩
            have hrange : sSup S - sInf S ≤ c := by
              have hh : sSup S ≤ sInf S + c := by
                apply csSup_le hne
                rintro z ⟨e, rfl⟩
                have hl : X e - c ≤ sInf S := by
                  apply le_csInf hne
                  rintro z ⟨f, rfl⟩
                  have hh := (abs_le.1 (hosc e f)).2
                  linarith
                linarith
              linarith
            have horder : 0 ≤ sSup S - sInf S := sub_nonneg.2 (csInf_le_csSup hne hbelow habove)
            have hsg := hasSubgaussianMGF_of_mem_Icc (μ := ν)
                hX.aemeasurable (Eventually.of_forall fun e => ⟨csInf_le hbelow ⟨e, rfl⟩, le_csSup habove ⟨e, rfl⟩⟩)
            exact (hsg.mgf_le u).trans (Real.exp_le_exp.2 (by
              simp [abs_of_nonneg horder]
              have hsq : (sSup S - sInf S) ^ 2 ≤ c ^ 2 := by gcongr
              nlinarith))
          have hf : (fun e => Real.exp (u * X e)) =
              fun e => Real.exp (u * ∫ f, X f ∂ν) * Real.exp (u * (X e - ∫ f, X f ∂ν)) := by
            funext e
            rw [← Real.exp_add]
            ring
          rw [hf, integral_const_mul]
          gcongr
        calc
          _ ≤ _ :=
            integral_mono hEi.integral_prod_right (hEGi.mul_const _) fun x => exp_integral_le_of_oscillation _
            (by fun_prop)
            (by grind) (hXo x)
          _ = _ := integral_mul_const _ _
          _ ≤ _ :=
            mul_le_mul_of_nonneg_right (ih _ G hG hGb (by
          intro i x y
          rw [← integral_sub (hXi _) (hXi _)]
          have hb : ∀ᵐ z ∂ν, ‖H (z, Function.update x i y) - H (z, x)‖ ≤ c := by
            apply Eventually.of_forall
            simpa [H, e, finiteMarkAppend_eq_snoc] using
              by grind
          simpa using norm_integral_le_of_norm_le_const hb)) (by positivity)
          _ = _ := by
            rw [mul_assoc, ← Real.exp_add]
            grind
    let m := ∫ y, F y ∂Measure.pi π
    have hf : (fun x => Real.exp (u * (F x - m))) =
        fun x => Real.exp (-u * m) * Real.exp (u * F x) := by
      funext x
      rw [← Real.exp_add]
      ring
    rw [hf, integral_const_mul]
    have hprod : Real.exp (-u * m) * Real.exp (u * m) = 1 := by
      rw [← Real.exp_add]
      simp
    calc
      _ ≤ Real.exp _ *
          (Real.exp _ * Real.exp _) :=
        by gcongr
      _ = _ := by grind
  have hh := product_centered_mgf_le _ (fun i => π (f i)) G
    (hF.comp e.measurable) (by grind) (by
    grind)
  have hm : ∫ x, G x ∂Measure.pi _ = ∫ x, F x ∂Measure.pi π :=
    hp.integral_comp' F
  rw [hm] at hh
  change ∫ x, Real.exp (u * (F _ - ∫ y, F y ∂Measure.pi π))
    ∂Measure.pi _ ≤ _ at hh
  rwa [hp.integral_comp' fun x => Real.exp (u * (F x - ∫ y, F y ∂Measure.pi π))] at hh

/-- Actual independent occurrence marks concentrate in the number of labels, not occurrences.
Replacing all occurrences of one label is the only oscillation hypothesis. -/
theorem label_block_centered_mgf_le [Fintype I] [DecidableEq J]
    (labels : I → J) (π) [IsProbabilityMeasure π]
    (F : (I → E) → ℝ) (hF : Measurable F) (R c) (hc : 0 ≤ c)
    (hbound : ∀ marks, |F marks| ≤ R)
    (hosc : ∀ j marks marks', (∀ i, labels i ≠ j → marks i = marks' i) → |F marks - F marks'| ≤ c)
    (u) :
    ∫ marks, Real.exp (u * (F marks - ∫ marks', F marks' ∂Measure.pi fun _ => π))
      ∂Measure.pi (fun _ => π) ≤ Real.exp (Fintype.card J * u ^ 2 * c ^ 2 / 8) := by
  let ν := Measure.pi fun _ : I => π
  let μ := Measure.pi fun _ : J => ν
  let G := F ∘ labelBlockReconstruct labels
  have hp : MeasurePreserving (labelBlockReconstruct labels (E := E))
    (Measure.pi fun _ => Measure.pi fun _ => π)
    (Measure.pi fun _ => π) := by
    classical
    refine ⟨labelBlockReconstruct_measurable labels, ?_⟩
    apply (Measure.pi_eq ?_).symm
    intro s hs
    rw [Measure.map_apply (labelBlockReconstruct_measurable labels) (MeasurableSet.univ_pi hs)]
    have hp : labelBlockReconstruct labels ⁻¹' (Set.univ.pi s) =
        Set.univ.pi (fun j : J => Set.univ.pi (fun i : I => if labels i = j then s i else Set.univ)) := by
      grind [labelBlockReconstruct]
    rw [hp, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    have he : ∀ j i, π (if labels i = j then s i else Set.univ) =
        if labels i = j then π (s i) else 1 := by
      intro j i
      split_ifs <;> simp
    simp_rw [he]
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro i hi
    simp
  have hh := fintype_product_centered_mgf_le (fun _ => ν) G (hF.comp (labelBlockReconstruct_measurable labels)) R c hc
    (by grind) (by
    intro j blocks new
    apply hosc j _ _
    have labelBlockReconstruct_update_other (i : I) (hi : labels i ≠ j) : labelBlockReconstruct labels (Function.update blocks j new) i = labelBlockReconstruct labels blocks i := by
      classical
      simp [labelBlockReconstruct, Function.update_of_ne hi]
    exact labelBlockReconstruct_update_other) u
  have hm : ∫ blocks, G blocks ∂μ = ∫ marks, F marks ∂ν := (integral_map hp.measurable.aemeasurable hF.aestronglyMeasurable).symm.trans
      (congrArg (fun m => ∫ marks, F marks ∂m) hp.map_eq)
  rw [hm] at hh
  have hi : ∫ blocks, Real.exp (u * (G blocks - ∫ marks, F marks ∂ν)) ∂μ =
      ∫ marks, Real.exp (u * (F marks - ∫ marks', F marks' ∂ν)) ∂ν := by
    have hmeas : Measurable fun marks => Real.exp (u * (F marks - ∫ marks', F marks' ∂ν)) :=
      by fun_prop
    exact (integral_map hp.measurable.aemeasurable hmeas.aestronglyMeasurable).symm.trans
      (congrArg (fun m => ∫ marks, Real.exp (u * (F marks - ∫ marks', F marks' ∂ν)) ∂m) hp.map_eq)
  linarith
end

section
variable {J : Type*} [Fintype J] [LinearOrder J]

/-- A uniform conditional fiber bound passes to the actual normalized countable reference law. -/
theorem historyMarkedReference_integral_le_of_fiber_bound (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ) (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
     [MeasurableSpace E] (π) [IsProbabilityMeasure π]
    (F : HistoryMarked dependent E → ℝ) (hF : Measurable F)
    (R C) (hbound : ∀ h, |F h| ≤ R)
    (hconditional : ∀ g, ∫ marks, F ⟨g, marks⟩
      ∂Measure.pi (fun _ : Fin (historyShapeLength dependent g) => π) ≤ C) :
    ∫ h, F h ∂historyMarkedReference dependent Δ π ≤ C := by
  let μ := historyMarkedReferenceRaw dependent Δ π
  let : IsFiniteMeasure μ := historyMarkedReferenceRaw_finite dependent hrefl hsymm Δ hΔ hlabels π
  let :=
    historyMarkedReference_probability dependent hrefl hsymm Δ hΔ hlabels π
  have hi : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable R
    (Eventually.of_forall fun h => by simp_all)
  have hc : Integrable (fun _ => C) μ := integrable_const C
  have hr : ∫ h, F h ∂μ ≤ ∫ _ : HistoryMarked dependent E, C ∂μ := by
    change ∫ h, F h ∂Measure.sum _ ≤ ∫ _ : HistoryMarked dependent E, C ∂Measure.sum _
    rw [integral_sum_measure hi, integral_sum_measure hc]
    apply Summable.tsum_le_tsum (fun g => ?_)
      (hasSum_integral_measure hi).summable (hasSum_integral_measure hc).summable
    rw [integral_smul_measure, integral_smul_measure,
      integral_map (historyMarked_measurable_mk dependent g).aemeasurable hF.aestronglyMeasurable,
      integral_map (historyMarked_measurable_mk dependent g).aemeasurable measurable_const.aestronglyMeasurable]
    simpa using mul_le_mul_of_nonneg_left (hconditional g) (ENNReal.toReal_nonneg)
  have he : ∫ h, F h ∂historyMarkedReference dependent Δ π ≤
      ∫ _ : HistoryMarked dependent E, C ∂historyMarkedReference dependent Δ π := by
    unfold historyMarkedReference
    rw [integral_smul_measure, integral_smul_measure]
    gcongr
  simp_all
end

section
variable {J : Type*} [Fintype J] [LinearOrder J]

/-- The genuine reference mean is one when every actual canonical mark fiber has mean one. -/
theorem historyMarkedReference_mean_one (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ) (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
     [MeasurableSpace E] (π) [IsProbabilityMeasure π]
    (m : HistoryMarked dependent E → ℝ) (hm : Measurable m) (R) (hbound : ∀ h, |m h| ≤ R)
    (hmean : ∀ g, ∫ marks, m ⟨g, marks⟩
      ∂Measure.pi (fun _ : Fin (historyShapeLength dependent g) => π) = 1) :
    ∫ h, m h ∂historyMarkedReference dependent Δ π = 1 := by
  have hu := historyMarkedReference_integral_le_of_fiber_bound dependent hrefl hsymm Δ hΔ hlabels
    π m hm R 1 hbound fun g => (hmean g).le
  have hl := historyMarkedReference_integral_le_of_fiber_bound dependent hrefl hsymm Δ hΔ hlabels
    π (fun h => -m h) hm.neg R _ (by grind)
    fun g => by rw [integral_neg, hmean g]
  rw [integral_neg] at hl
  linarith

/-- Actual source mean-one and label-block oscillation prove the mass MGF under the true infinite reference.
The hypotheses describe the actual measurable mass function, its finite recursion mean, and geometric locality.
No mass concentration or statistical rate bound is a premise. -/
theorem historyMarkedReference_mass_mgf (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ) (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
     [MeasurableSpace E] [Nonempty E] (π) [IsProbabilityMeasure π]
    (m) (hm : Measurable m)
    (R c) (hc : 0 ≤ c) (hbound : ∀ h, |m h| ≤ R)
    (hmean : ∀ g, ∫ marks, m ⟨g, marks⟩
      ∂Measure.pi (fun _ : Fin (historyShapeLength dependent g) => π) = 1)
    (hosc : ∀ g j (marks marks' : Fin _ → E),
      (∀ i, historyShapeCanonicalLabels dependent g i ≠ j → marks i = marks' i) →
        |m ⟨g, marks⟩ - m ⟨g, marks'⟩| ≤ c) (u) :
    ∫ h, Real.exp (u * (m h - 1)) ∂historyMarkedReference dependent Δ π ≤
      Real.exp (Fintype.card J * u ^ 2 * c ^ 2 / 8) := by
  apply historyMarkedReference_integral_le_of_fiber_bound dependent hrefl hsymm Δ hΔ hlabels π (fun h => Real.exp (u * (m h - 1))) (by fun_prop)
    _ _ (by
    intro h
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.2
    calc
      _ ≤ _ := le_abs_self _
      _ = _ := abs_mul _ _
      _ ≤ |u| * (R + 1) := mul_le_mul_of_nonneg_left
        (by grind) (abs_nonneg _))
  intro g
  have hmf : Measurable fun marks => m _ :=
    hm.comp (historyMarked_measurable_mk dependent g)
  have hh := label_block_centered_mgf_le _ π
    _ hmf R c hc (by grind) (hosc g) u
  rwa [hmean g] at hh
end

section
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The source mean-one power normalizer is at least one, by the actual tangent inequality. -/
theorem massPowerNormalizer_one_le (μ) [IsProbabilityMeasure μ]
    (m : Ω → ℝ) (hm : Measurable m) (n l b) (hl : 0 < l)
    (hbound : ∀ ω, l ≤ m ω ∧ m ω ≤ b) (hmean : ∫ ω, m ω ∂μ = 1) :
    1 ≤ massPowerNormalizer μ m n := by
  have hi := massPower_integrable μ m hm 1 l b hl hbound
  have him : Integrable m μ := by measurability
  have hh : ∫ ω, 1 + n * (m ω - 1) ∂μ ≤ ∫ ω, m ω ^ n ∂μ :=
    integral_mono (by fun_prop) (massPower_integrable μ m hm n l b hl hbound)
      fun ω => one_add_mul_sub_le_pow (by grind) n
  have he : ∫ ω, 1 + n * (m ω - 1) ∂μ = 1 := by
    exact (integral_add (integrable_const 1) (by fun_prop)).trans (by rw [integral_const_mul, integral_sub him (integrable_const 1), hmean]; simp)
  rwa [he] at hh

/-- The true mass-power tilt of a measurable event is its normalized weighted indicator integral. -/
theorem massPowerTilt_real_apply (μ) [IsProbabilityMeasure μ]
    (m) (hm : Measurable m) (n l b) (hl : 0 < l)
    (hbound : ∀ ω, l ≤ m ω ∧ m ω ≤ b) (S : Set Ω) (hS : MeasurableSet S) :
    (massPowerTilt μ m n).real S =
      ∫ ω, S.indicator (fun ω => m ω ^ n / massPowerNormalizer μ m n) ω ∂μ := by
  rw [← integral_indicator_one hS, massPowerTilt,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (by simp)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  have hp : 0 ≤ m ω ^ n / massPowerNormalizer μ m n :=
    div_nonneg (pow_nonneg (by grind) _) (massPowerNormalizer_pos μ m hm n l b hl hbound).le
  by_cases hω : ω ∈ S <;> simp [hω, ENNReal.toReal_ofReal hp]

/-- A positive bounded mass has an integrable exponential at every real parameter. -/
theorem boundedMass_exp_integrable (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m) (hm : Measurable m) (l b) (hl : 0 < l)
    (hbound : ∀ ω, l ≤ m ω ∧ m ω ≤ b) (u) :
    Integrable (fun ω => Real.exp (u * (m ω - 1))) μ := by
  apply Integrable.of_bound (by fun_prop)
    _
  apply Eventually.of_forall
  intro ω
  change ‖Real.exp (u * (m ω - 1))‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.2
  have hz : |m ω - 1| ≤ |b| + 1 := by
    grind
  exact (le_abs_self _).trans (by simpa using mul_le_mul_of_nonneg_left hz (abs_nonneg u))

/-- The source mass-power tilted exceptional tail follows from its actual mean-one MGF.
This is a probability lemma; the history MGF is established independently from finite label blocks. -/
theorem massPowerTilt_abs_tail (μ) [IsProbabilityMeasure μ]
    (m : Ω → ℝ) (hm : Measurable m) (n : ℕ) (l b) (hl : 0 < l)
    (hbound : ∀ ω, l ≤ m ω ∧ m ω ≤ b) (hmean : ∫ ω, m ω ∂μ = 1)
    (a ε) (ha : 0 < a)
    (hmgf : ∀ u, ∫ ω, Real.exp (u * (m ω - 1)) ∂μ ≤ Real.exp (a * u ^ 2))
    (hε : 8 * a * n ≤ ε) :
    (massPowerTilt μ m n).real {ω | ε < |m ω - 1|} ≤ 2 * Real.exp (-ε ^ 2 / (8 * a)) := by
  have he0 : 0 ≤ ε := by nlinarith
  have hr : (massPowerTilt μ m n).real {ω | ε < m ω - 1} ≤ Real.exp (-ε ^ 2 / (8 * a)) := by
    have hs : 0 ≤ ε / (2 * a) - n ∧
      -(ε / (2 * a) - n) * ε + a * (n + (ε / (2 * a) - n)) ^ 2 ≤
        -ε ^ 2 / (8 * a) := by
      have he0 : 0 ≤ ε := by nlinarith
      have hu : 0 ≤ ε / (2 * a) - n := by
        apply sub_nonneg.2
        apply (le_div_iff₀ (by positivity)).2
        nlinarith
      have he : n * ε ≤ ε ^ 2 / (8 * a) := by
        apply (le_div_iff₀ (by positivity)).2
        nlinarith
      have hid : -(ε / (2 * a) - n) * ε + a * (n + (ε / (2 * a) - n)) ^ 2 =
          n * ε - 2 * (ε ^ 2 / (8 * a)) := by grind
      grind
    calc
      _ ≤ _ :=
        (by
          let S := {ω | ε < m ω - 1}
          have hS : MeasurableSet S := by measurability
          have hI := massPower_integrable μ m hm n l b hl hbound
          rw [massPowerTilt_real_apply μ m hm n l b hl hbound S hS, ← integral_const_mul]
          apply integral_mono (by fun_prop)
            ((boundedMass_exp_integrable μ m hm l b hl hbound _).const_mul _)
          intro ω
          by_cases hω : ω ∈ S
          · simp [Set.indicator_of_mem hω]
            have hm0 : 0 ≤ m ω := by grind
            calc
              _ ≤ _ := div_le_self (by positivity) (massPowerNormalizer_one_le μ m hm n l b hl hbound hmean)
              _ ≤ _ := (by
              have hbase : m ω ≤ Real.exp (m ω - 1) := by
                have hh := Real.add_one_le_exp (m ω - 1)
                linarith
              calc
                _ ≤ _ := by gcongr
                _ = _ := (Real.exp_nat_mul _ _).symm)
              _ ≤ _ := by
                rw [← Real.exp_add]
                apply Real.exp_le_exp.2
                have hh : ε ≤ m ω - 1 := hω.le
                nlinarith
          · simp [Set.indicator_of_notMem hω]
            positivity : (massPowerTilt μ m n).real {ω | ε < m ω - 1} ≤
          Real.exp (-(ε / (2 * a) - ↑n) * ε) * ∫ ω, Real.exp ((n + (ε / (2 * a) - ↑n)) * (m ω - 1)) ∂μ)
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left (hmgf _) (by positivity)
      _ ≤ _ := by rw [← Real.exp_add]; simp_all
  have hlower : (massPowerTilt μ m n).real {ω | m ω - 1 < -ε} ≤ Real.exp (-ε ^ 2 / (8 * a)) := by
    have massPowerTilt_left_chernoff (u) (hu : 0 ≤ u) : (massPowerTilt μ m n).real {ω | m ω - 1 < -ε} ≤
      Real.exp (-u * ε) * ∫ ω, Real.exp (-u * (m ω - 1)) ∂μ := by
      let S := {ω | m ω - 1 < -ε}
      have hS : MeasurableSet S := by measurability
      have hI := massPower_integrable μ m hm n l b hl hbound
      rw [massPowerTilt_real_apply μ m hm n l b hl hbound S hS, ← integral_const_mul]
      apply integral_mono (by fun_prop)
        ((boundedMass_exp_integrable μ m hm l b hl hbound _).const_mul _)
      intro ω
      by_cases hω : ω ∈ S
      · simp [Set.indicator_of_mem hω]
        have hm0 : 0 ≤ m ω := by grind
        calc
          _ ≤ _ := div_le_self (by positivity) (massPowerNormalizer_one_le μ m hm n l b hl hbound hmean)
          _ ≤ 1 := pow_le_one₀ hm0 (by grind)
          _ ≤ _ := by
            rw [← Real.exp_add]
            apply Real.one_le_exp_iff.2
            have hh : m ω - 1 ≤ -ε := hω.le
            nlinarith
      · simp [Set.indicator_of_notMem hω]
        positivity
    calc
      _ ≤ _ :=
        massPowerTilt_left_chernoff _ (by positivity)
      _ ≤ Real.exp _ * Real.exp (a * (-(ε / (2 * a))) ^ 2) :=
        mul_le_mul_of_nonneg_left (hmgf _) (by positivity)
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 ((by
        have hid : -(ε / (2 * a)) * ε + a * (-(ε / (2 * a))) ^ 2 =
            -2 * (ε ^ 2 / (8 * a)) := by grind
        simp [neg_div]
        have hn : 0 ≤ ε ^ 2 / (8 * a) := by positivity
        linarith))
  have hset : {ω | ε < |m ω - 1|} = {ω | ε < m ω - 1} ∪ {ω | m ω - 1 < -ε} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, lt_abs]
    grind
  exact hset ▸ (measureReal_union_le _ _).trans (by linarith)
end

end NearlyMinimax
