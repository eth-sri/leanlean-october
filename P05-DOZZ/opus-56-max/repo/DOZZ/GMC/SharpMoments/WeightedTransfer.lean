module

public import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency
public import DOZZ.GMC.Assembly.AdmissibleGMC
public import DOZZ.GMC.Moments.RegularizedScale
public import DOZZ.GMC.Moments.InversionKernelLaw
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.GMC.SharpMoments.ArbitraryCenter
public import DOZZ.GMC.SharpMoments.BallScaling
public import DOZZ.GMC.SharpMoments.ExteriorScale
public import DOZZ.GMC.Construction.RootedMeasureKernel
public import DOZZ.Statements.Complex.ComplexPolydisc

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {μ : Measure ℂ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr}
  (hX : IsEquatorGFF P X) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (z : ℂ)
  (hM : IsGMCOf P X γ M) (ρ : ℝ) {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) (hρ : 0 < ρ)
  (hρ8 : ρ ≤ 1 / 8) {w : ℂ → ℝ≥0} (R : ℝ) (hw : Measurable w) {c : ℝ≥0} (hwc : ∀ y, w y ≤ c)
  {p : ℝ} (hp : 0 < p) (hp4 : p < 4 / γ ^ 2)

include hX hγ hγ2 hM hXc in
/-- Cutoff integrals of a bounded Borel function supported in a closed disk converge in `L¹` to
the integral against any `IsGMCOf` version. -/
theorem regularizedGMC_integral_l1_tendsto {f : ℂ → ℝ} (hf : Measurable f) (Lb : ℝ) (hfb : ∀ x, |f x| ≤ Lb) (hfR : ∀ x ∉ Metric.closedBall 0 R, f x = 0) :
    Tendsto (fun r => ∫⁻ ω, ENNReal.ofReal
      |∫ x, f x ∂regularizedGMC P Xc γ r ω - ∫ x, f x ∂M ω| ∂P) atTop (𝓝 0) := by
  classical
  let I : Set ℝ := {γ}
  let Mfam : ℝ → Ω → Measure ℂ := fun η =>
    if hη : η ∈ Set.Ioo (0 : ℝ) 2 then Classical.choose ((show ∀ η ∈ Set.Ioo (0 : ℝ) 2, ∃ N : Ω → Measure ℂ, IsGMCOf P X η N by
      intro η hη
      obtain ⟨_, N, _, hN⟩ := equatorGFF_circle_average_GMC_exists P X hX η hη.1 hη.2
      grind) η hη) else 0
  have hMfam : ∀ η ∈ Set.Ioo (0 : ℝ) 2, IsGMCOf P X η (Mfam η) := by
    grind
  have hbound r :
      ∫⁻ ω, ENNReal.ofReal
        |∫ x, f x ∂regularizedGMC P Xc γ r ω - ∫ x, f x ∂M ω| ∂P ≤ (fun r => ⨆ η ∈ I, ⨆ (g : ℂ → ℝ) (_ : Measurable g)
                                                    (_ : ∀ x, |g x| ≤ Lb) (_ : ∀ x ∉  Metric.closedBall (0 : ℂ) R , g x = 0),
                                                    ∫⁻ ω, ENNReal.ofReal
                                                      |∫ x, g x ∂regularizedGMC P Xc η r ω - ∫ x, g x ∂Mfam η ω| ∂P) r := by
    rw [show ∫⁻ ω, ENNReal.ofReal _ ∂P =
        ∫⁻ ω, ENNReal.ofReal
          |∫ x, f x ∂regularizedGMC P Xc γ r ω - ∫ x, f x ∂Mfam γ ω| ∂P by
        apply lintegral_congr_ae
        filter_upwards [ equatorGFF_GMC_unique_ae P hX γ hM (hMfam γ ⟨hγ, hγ2⟩) ] with ω hω
        grind]
    refine le_iSup_of_le γ ?_
    refine le_iSup_of_le (Set.mem_singleton γ) ?_
    refine le_iSup_of_le f ?_
    refine le_iSup_of_le hf ?_
    refine le_iSup_of_le hfb ?_
    exact le_iSup_of_le hfR le_rfl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (equatorGFF_GMC_uniform_L1 hX hXc hMfam I (by grind) (by grind) (isCompact_closedBall ..) Lb)
    (fun _ => zero_le) hbound

include hw

/-- A boundedly weighted disk mass, as a real number, is the integral of the weighted
indicator. -/
theorem weightedSetLIntegral_toReal_eq_integral :
    (∫⁻ x in Metric.ball z ρ,  w (x - z)  ∂μ).toReal =
      ∫ x, (Metric.ball z ρ).indicator (fun x => (w (x - z) : ℝ)) x ∂μ := by
  have hmeas : Measurable fun x => (Metric.ball z ρ).indicator (fun x => (w (x - z) : ℝ)) x :=
    (measurable_coe_nnreal_real.comp (by fun_prop)).indicator Metric.isOpen_ball.measurableSet
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => by
      by_cases hx : x ∈ Metric.ball z ρ <;> simp [hx]) hmeas.aestronglyMeasurable,
    ← lintegral_indicator Metric.isOpen_ball.measurableSet]
  congr 1
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ Metric.ball z ρ <;> simp [hx]

include hX hγ hγ2 hM hXc hwc

/-- Boundedly weighted cutoff masses of a disk converge in probability along the integer
cutoffs. -/
theorem regularizedGMC_weighted_mass_tendstoInMeasure :
    TendstoInMeasure P (fun (n : ℕ) ω => (∫⁻ x in Metric.ball z ρ,  w (x - z) 
        ∂regularizedGMC P Xc γ n ω).toReal) atTop
       fun ω => (∫⁻ x in Metric.ball z ρ,  w (x - z)  ∂M ω).toReal  := by
  have hB : MeasurableSet (Metric.ball z ρ) := Metric.isOpen_ball.measurableSet
  set f : ℂ → ℝ := fun x => (Metric.ball z ρ).indicator (fun x => (w (x - z))) x with hfdef
  have hwm  :=
    measurable_coe_nnreal_ennreal.comp (hw.comp (measurable_id.sub_const z))
  have hL1 := regularizedGMC_integral_l1_tendsto (P := P) (X := X) (γ := γ) (M := M) (Xc := Xc) (f := f) hX hγ hγ2 hM hXc _ (by fun_prop) c (by
      intro x
      by_cases hx : x ∈ Metric.ball z ρ
      · simp_all
      simp_all) (by
      intro x hx
      have hxB : x ∉ _ := fun h => hx (ball_subset_closedBall_norm_add z ρ h)
      simp [hfdef, hxB])
  refine DOZZ.Assembly.tendstoInMeasure_of_tendsto_lintegral_ofReal_abs P _ _ (by
      intro n
      refine (ENNReal.measurable_toReal.comp ((Measure.measurable_lintegral (hwm.indicator hB)).comp
                                                (regularizedGMC_measurable    γ n hX hXc))).aestronglyMeasurable.congr
        (Eventually.of_forall fun ω => ?_)
      simp_all) (ENNReal.measurable_toReal.comp_aemeasurable
                                                                                    (gmc_setLIntegral_aemeasurable     hX hγ hγ2 hM hwm hB)).aestronglyMeasurable ?_
  refine (hL1.comp tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp only [Function.comp_apply, weightedSetLIntegral_toReal_eq_integral  z ρ hw, hfdef]

omit hX hγ hγ2 hM hXc hw in
/-- Boundedly weighted masses are dominated by the bound times the mass of the disk. -/
theorem weightedSetLIntegral_le_const_mul :
    ∫⁻ x in Metric.ball z ρ,  w (x - z)  ∂μ ≤ c * μ (Metric.ball z ρ) := (lintegral_mono fun x => ENNReal.coe_le_coe.mpr (hwc _)).trans_eq (by simp)

include hρ hρ8 hp hp4

/-- Moments of every positive subcritical order of a boundedly weighted small-disk mass converge
along the integer cutoffs. -/
theorem gmc_weighted_ball_moment_tendsto :
    Tendsto (fun n : ℕ => ∫⁻ ω, (∫⁻ x in Metric.ball z ρ, (w (x - z) : ℝ≥0∞)
        ∂regularizedGMC P Xc γ n ω) ^ p ∂P) atTop
      (𝓝 (∫⁻ ω, (∫⁻ x in Metric.ball z ρ, (w (x - z) : ℝ≥0∞) ∂M ω) ^ p ∂P)) := by
  let _ : IsProbabilityMeasure P := hX.1
  have hB : MeasurableSet (Metric.ball z ρ) := Metric.isOpen_ball.measurableSet
  have hwm : Measurable fun x : ℂ => (w (x - z) : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (hw.comp (measurable_id.sub_const z))
  set p' : ℝ := (p + 4 / γ ^ 2) / 2 with hp'
  have hpp' : p < p' := by linarith
  have hp'0 : 0 < p' := hp.trans hpp'
  obtain ⟨K, hK, hKb⟩ := regularizedGMC_ball_moment_uniform_any_center hX hγ hγ2 p' z ρ hρ hρ8 (by linarith) hXc
  have hcK : (c : _) ^ p' * K ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp'0.le ENNReal.coe_ne_top) hK.ne
  refine lintegral_rpow_tendsto_of_uniform_moment ?_ hcK (fun n => ?_) (gmc_setLIntegral_aemeasurable hX hγ hγ2 hM hwm hB) (fun n => ?_) (regularizedGMC_weighted_mass_tendstoInMeasure hX hγ hγ2 z hM ρ hXc hw hwc) (Or.inl ⟨hp, hpp'⟩) fun n => ?_
  rotate_left
  · have hm : Measurable fun ω => ∫⁻ x, _ ∂_ :=
      (Measure.measurable_lintegral (hwm.indicator hB)).comp
        (regularizedGMC_measurable γ n hX hXc)
    refine hm.aemeasurable.congr (Eventually.of_forall fun ω => ?_)
    simp only [lintegral_indicator hB]
  · filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ n] with ω hω
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
      (weightedSetLIntegral_le_const_mul z ρ hwc)
  swap
  · refine Eventually.of_forall fun ω => ?_
    have := hM.1 ω
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
      (weightedSetLIntegral_le_const_mul z ρ hwc)
  · have hmass : AEMeasurable (fun ω => regularizedGMC P Xc γ n ω _ ^ p') P :=
      (((Measure.measurable_coe hB).comp
        (regularizedGMC_measurable γ n hX hXc)).pow_const p').aemeasurable
    exact ((lintegral_mono fun ω => ENNReal.rpow_le_rpow
(weightedSetLIntegral_le_const_mul z ρ hwc) hp'0.le).trans_eq (by
rw [lintegral_congr fun ω => ENNReal.mul_rpow_of_nonneg _ _ hp'0.le,
lintegral_const_mul'' _ hmass]
rfl)).trans (mul_le_mul' le_rfl (hKb n (Nat.cast_nonneg n)))

omit hXc

/-- The location transfer of positive subcritical moments of boundedly weighted small-disk
masses, for `IsGMCOf` limits. -/
theorem gmc_weighted_ball_moment_transfer (z₀ : ℂ) (hR : 0 ≤ R) (hzR : ‖z‖ + ρ ≤ R) (hz₀R : ‖z₀‖ + ρ ≤ R) :
    ∫⁻ ω, (∫⁻ x in Metric.ball z ρ,  w (x - z)  ∂M ω) ^ p ∂P ≤
      ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + R))) / 2 *
          |p ^ 2 - p|)) * ENNReal.ofReal ((1 + R) ^ 4) ^ |p| *
        ∫⁻ ω, (∫⁻ x in Metric.ball z₀ ρ,  w (x - z₀)  ∂M ω) ^ p ∂P := by
  obtain ⟨Xc, hXc, -⟩ := hM.2
  set T : ℝ≥0∞ := ENNReal.ofReal _ * ENNReal.ofReal _ ^ |p| with hT
  have hcut (n : ℕ) : ∫⁻ ω, (∫⁻ x in _,  _  ∂regularizedGMC P Xc γ n ω) ^ p ∂P ≤
              T * ∫⁻ ω, (∫⁻ x in _,  _ 
                ∂regularizedGMC P Xc γ n ω) ^ p ∂P := cutoff_translate_moment_le γ hX hXc (Nat.cast_nonneg n) z₀ z hR ρ hw p hzR hz₀R c hwc
  exact le_of_tendsto_of_tendsto' (gmc_weighted_ball_moment_tendsto hX hγ hγ2 z hM ρ hXc hρ hρ8 hw hwc hp hp4) (ENNReal.Tendsto.const_mul (gmc_weighted_ball_moment_tendsto hX hγ hγ2 z₀ hM ρ hXc hρ hρ8 hw hwc hp hp4) (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
                                                                                                                                                                                                             (by simp)))) hcut

end DOZZ.Proofs
