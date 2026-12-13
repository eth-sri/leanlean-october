module
public import DOZZ.GMC.Construction.GMCBoxMassLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import DOZZ.GMC.Construction.ReferenceMeasureFinite

open MeasureTheory Filter Topology
open scoped Distributions ENNReal NNReal BoundedContinuousFunction

namespace DOZZ.Proofs

@[expose] public section

/-- For each fixed nonnegative bounded continuous weight, the weighted cutoff box mass converges
in measure to the weighted mass of any `IsGMCOf` limit. -/
theorem regularizedGMC_withDensity_box_mass_tendstoInMeasure
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ : ℝ)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (w : BoundedContinuousFunction ℂ ℝ) (hw : ∀ z, 0 ≤ w z)
    (i : ℚ × ℚ) :
    TendstoInMeasure P
      (fun r ω => ((regularizedGMC P Xc γ r ω).withDensity
        (fun z => ENNReal.ofReal (w z)) (gmcLowerBox i)).toReal) atTop
      (fun ω => ((M ω).withDensity
        (fun z => ENNReal.ofReal (w z)) (gmcLowerBox i)).toReal) := by
  let _ := hX.1
  let B := gmcLowerBox i
  let ib : ℂ → ℝ := B.indicator (fun _ => (1 : ℝ))
  let W : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (w z)
  let νr : ℝ → Ω → Measure ℂ := fun r ω => (regularizedGMC P Xc γ r ω).withDensity W
  let ν : Ω → Measure ℂ := fun ω => (M ω).withDensity W
  have hB : MeasurableSet B := gmcLowerBox_measurableSet i
  have hib : Measurable ib := measurable_const.indicator hB
  have hW : Measurable W := ENNReal.measurable_ofReal.comp w.continuous.measurable
  have hWbound : ∀ z, W z ≤ ENNReal.ofReal ‖w‖ := fun z =>
    ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (w.norm_coe_le_norm z)))
  have hWint (μ : Measure ℂ) (hμ : μ Set.univ ≠ ∞) : ∫⁻ z, W z ∂μ ≠ ∞ :=
    ((lintegral_mono hWbound).trans_lt (by
      rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hμ))).ne
  have hIntEq (μ : Measure ℂ) (f : BoundedContinuousFunction ℂ ℝ) :
      ∫ z, f z ∂μ.withDensity W = ∫ z, (w * f) z ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul hW (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f]
    exact integral_congr_ae (ae_of_all _ fun z => by simp [W, ENNReal.toReal_ofReal (hw z), smul_eq_mul])
  have hgapLe (n : ℕ) (z : ℂ) : |ib z - gmcLowerBoxApprox i n z| ≤ 1 := by
    have h := gmcLowerBoxApprox_bounds i n z
    rw [abs_le]; by_cases hz : z ∈ B <;> simp [ib, hz] <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  -- Weighted reference ramp gap vanishes as n → ∞
  let gapRef : ℕ → ℂ → ℝ≥0∞ := fun n z => ENNReal.ofReal (|ib z - gmcLowerBoxApprox i n z| * w z)
  have hRefTendsto : Tendsto (fun n => ∫⁻ z, gapRef n z ∂gmcReferenceMeasure) atTop (𝓝 0) := by
    simpa using tendsto_lintegral_of_dominated_convergence (fun _ : ℂ => ENNReal.ofReal ‖w‖)
      (fun n => ENNReal.measurable_ofReal.comp
        ((continuous_abs.measurable.comp (hib.sub (gmcLowerBoxApprox i n).continuous.measurable)).mul
          w.continuous.measurable))
      (fun n => ae_of_all _ fun z => by
        rw [ENNReal.ofReal_mul (abs_nonneg _)]
        exact (mul_le_mul' (ENNReal.ofReal_le_ofReal (hgapLe n z)) (hWbound z)).trans_eq (by simp))
      (by rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top gmcReferenceMeasure_univ_ne_top)
      (ae_of_all _ fun z => by
        have h0 : Tendsto (fun n => |ib z - gmcLowerBoxApprox i n z| * w z) atTop (𝓝 0) := by
          simpa using ((tendsto_const_nhds.sub (gmcLowerBoxApprox_tendsto i z)).abs).mul_const (w z)
        simpa [gapRef] using (ENNReal.continuous_ofReal.tendsto 0).comp h0)
  -- Markov bound for weighted cutoff box-mass error
  have hCutoffErr (r : ℝ) (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
      P {ω | ε ≤ |(νr r ω B).toReal - ∫ z, gmcLowerBoxApprox i n z ∂νr r ω|} ≤
        (∫⁻ z, gapRef n z ∂gmcReferenceMeasure) / ENNReal.ofReal ε := by
    let φ : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal |ib z - gmcLowerBoxApprox i n z|
    have hφ : Measurable φ := ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp (hib.sub (gmcLowerBoxApprox i n).continuous.measurable))
    have hμ := regularizedGMC_measurable P X hX Xc hXc γ r
    have hν : Measurable (νr r) := Measure.measurable_of_measurable_coe _ fun A hA => by
      simpa [νr, withDensity_apply W hA, ← lintegral_indicator hA] using
        (Measure.measurable_lintegral (hW.indicator hA)).comp hμ
    have hgapExp : ∫⁻ ω, ∫⁻ z, φ z ∂νr r ω ∂P = ∫⁻ z, gapRef n z ∂gmcReferenceMeasure := by
      calc ∫⁻ ω, ∫⁻ z, φ z ∂νr r ω ∂P
          = ∫⁻ ω, ∫⁻ z, W z * φ z ∂regularizedGMC P Xc γ r ω ∂P :=
            lintegral_congr fun ω => lintegral_withDensity_eq_lintegral_mul _ hW hφ
        _ = ∫⁻ z, W z * φ z ∂gmcReferenceMeasure :=
            regularizedGMC_lintegral_test_eq_reference P X hX Xc hXc γ r _ (hW.mul hφ)
        _ = _ := lintegral_congr fun z => by
            simp only [gapRef, W, φ, ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
    have hfin : ∀ᵐ ω ∂P, IsFiniteMeasure (νr r ω) := by
      have htot : ∫⁻ ω, νr r ω Set.univ ∂P ≠ ∞ := by
        rw [show (∫⁻ ω, νr r ω Set.univ ∂P) = ∫⁻ z, W z ∂gmcReferenceMeasure by
          simpa [νr, withDensity_apply] using
            regularizedGMC_lintegral_test_eq_reference P X hX Xc hXc γ r W hW]
        exact hWint _ gmcReferenceMeasure_univ_ne_top
      exact (ae_lt_top ((Measure.measurable_coe MeasurableSet.univ).comp hν) htot).mono fun _ h => ⟨h⟩
    refine (measure_mono_ae (hfin.mono fun ω hfinω hω => ?_)).trans <|
      (meas_ge_le_lintegral_div ((Measure.measurable_lintegral hφ).comp hν).aemeasurable
        (ENNReal.ofReal_pos.mpr hε).ne' ENNReal.ofReal_ne_top).trans_eq (by rw [hgapExp])
    have hIbInt : Integrable ib (νr r ω) :=
      (MemLp.of_bound hib.aestronglyMeasurable 1 (ae_of_all _ fun z => by
        by_cases hz : z ∈ B <;> simp [ib, hz])).integrable le_rfl
    have hFInt : Integrable (gmcLowerBoxApprox i n) (νr r ω) :=
      (MemLp.of_bound (gmcLowerBoxApprox i n).continuous.aestronglyMeasurable 1 (ae_of_all _ fun z => by
        have h := gmcLowerBoxApprox_bounds i n z
        rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [h.1], h.2⟩)).integrable le_rfl
    have hdist : |(νr r ω B).toReal - ∫ z, gmcLowerBoxApprox i n z ∂νr r ω| ≤
        (∫⁻ z, φ z ∂νr r ω).toReal := by
      have h := dist_integral_le_lintegral_edist hIbInt hFInt
      rw [show (∫ z, ib z ∂νr r ω) = (νr r ω B).toReal from integral_indicator_one hB,
        show (∫⁻ z, edist (ib z) (gmcLowerBoxApprox i n z) ∂νr r ω) = ∫⁻ z, φ z ∂νr r ω from
          lintegral_congr fun z => by simp [φ, edist_dist, Real.dist_eq]] at h
      simpa [Real.dist_eq] using h
    have hgapTop : (∫⁻ z, φ z ∂νr r ω) ≠ ∞ :=
      ((lintegral_mono fun z => ENNReal.ofReal_le_one.mpr (hgapLe n z)).trans_lt
        (by simpa using measure_lt_top (νr r ω) Set.univ)).ne
    exact (ENNReal.ofReal_le_iff_le_toReal hgapTop).2 (hω.trans hdist)
  -- Base limit in measure as n → ∞
  have hm0 : equatorGFFRawDistributionSigma X ≤ mΩ :=
    (measurable_pi_iff.mpr fun g => (hX.2 g).1).comap_le
  have hBaseTest : TendstoInMeasure P
      (fun n ω => ∫ z, gmcLowerBoxApprox i n z ∂ν ω) atTop (fun ω => (ν ω B).toReal) := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) (ae_of_all _ fun ω => by
      have _ := isFiniteMeasure_withDensity (hWint (M ω) (@measure_ne_top ℂ _ (M ω) (hM.1 ω) Set.univ))
      simpa [Measure.real] using gmcLowerBoxApprox_integral_tendsto (i := i) (μ := ν ω))
    obtain ⟨g, hgm, hgae⟩ := equatorGFF_GMC_testIntegral_raw_measurable_version_of_IsGMCOf
      P X hX γ M hM (w * gmcLowerBoxApprox i n)
    exact ((hgm.mono hm0 le_rfl).aemeasurable.congr (hgae.mono fun ω hω => by
      simpa [ν, hIntEq] using hω.symm)).aestronglyMeasurable
  -- Convergence in measure of cutoff weighted test integrals
  obtain ⟨Yc, hYc, hYlim⟩ := hM.2
  have hConvTest (f : BoundedContinuousFunction ℂ ℝ) :
      TendstoInMeasure P (fun r ω => ∫ z, f z ∂νr r ω) atTop (fun ω => ∫ z, f z ∂ν ω) :=
    TendstoInMeasure.congr
      (fun r => (regularizedGMC_ae_eq_of_circleAverage P X hX Xc Yc hXc hYc γ r).mono fun ω hω => by
        simp [νr, hω, hIntEq])
      (ae_of_all P fun ω => (hIntEq (M ω) f).symm) (hYlim (w * f))
  -- Combine via ε/3 triangle inequality
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  set ε₃ : ℝ := ε / 3; have hε₃ : 0 < ε₃ := by positivity
  set den : ℝ≥0∞ := ENNReal.ofReal ε₃
  set η : ℝ≥0∞ := min δ 1; have hη : 0 < η := lt_min hδ one_pos
  set large : ℝ≥0∞ := η / 2; set small : ℝ≥0∞ := large / 2
  have hlarge : 0 < large := ENNReal.div_pos hη.ne' (by norm_num)
  have hsmall : 0 < small := ENNReal.div_pos hlarge.ne' (by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp <|
    (ENNReal.tendsto_nhds_zero.mp hRefTendsto (small * den) (by positivity)).and
    (ENNReal.tendsto_nhds_zero.mp ((tendstoInMeasure_iff_norm.mp hBaseTest) ε₃ hε₃) small hsmall)
  have hcutErr (r : ℝ) : P {ω | ε₃ ≤ ‖(νr r ω B).toReal - ∫ z, gmcLowerBoxApprox i N z ∂νr r ω‖} ≤ small := by
    simpa [den, Real.norm_eq_abs] using (hCutoffErr r N ε₃ hε₃).trans
      ((ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hε₃).ne' ENNReal.ofReal_ne_top).2 (hN N le_rfl).1)
  filter_upwards [ENNReal.tendsto_nhds_zero.mp
    ((tendstoInMeasure_iff_norm.mp (hConvTest (gmcLowerBoxApprox i N))) ε₃ hε₃) large hlarge] with r hr
  have hsub : {ω | ε ≤ ‖(νr r ω B).toReal - (ν ω B).toReal‖} ⊆
      {ω | ε₃ ≤ ‖(νr r ω B).toReal - ∫ z, gmcLowerBoxApprox i N z ∂νr r ω‖} ∪
      ({ω | ε₃ ≤ ‖(∫ z, gmcLowerBoxApprox i N z ∂νr r ω) - ∫ z, gmcLowerBoxApprox i N z ∂ν ω‖} ∪
       {ω | ε₃ ≤ ‖(∫ z, gmcLowerBoxApprox i N z ∂ν ω) - (ν ω B).toReal‖}) := fun ω hω => by
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le, Real.norm_eq_abs] at h hω
    linarith [abs_sub_le ((νr r ω B).toReal) (∫ z, gmcLowerBoxApprox i N z ∂νr r ω) ((ν ω B).toReal),
      abs_sub_le (∫ z, gmcLowerBoxApprox i N z ∂νr r ω) (∫ z, gmcLowerBoxApprox i N z ∂ν ω) ((ν ω B).toReal)]
  have hhalf (a : ℝ≥0∞) : a / 2 + a / 2 = a := by
    rw [ENNReal.div_add_div_same, ← two_mul, mul_comm]; exact ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)
  calc P {ω | ε ≤ ‖(νr r ω B).toReal - (ν ω B).toReal‖}
      ≤ P {ω | ε₃ ≤ ‖(νr r ω B).toReal - ∫ z, gmcLowerBoxApprox i N z ∂νr r ω‖} +
        (P {ω | ε₃ ≤ ‖(∫ z, gmcLowerBoxApprox i N z ∂νr r ω) - ∫ z, gmcLowerBoxApprox i N z ∂ν ω‖} +
         P {ω | ε₃ ≤ ‖(∫ z, gmcLowerBoxApprox i N z ∂ν ω) - (ν ω B).toReal‖}) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _))
    _ ≤ small + (large + small) := add_le_add (hcutErr r) (add_le_add hr (hN N le_rfl).2)
    _ = (small + small) + large := by ac_rfl
    _ = η := by rw [show small + small = large from hhalf _, hhalf _]
    _ ≤ δ := min_le_left δ 1

end
end DOZZ.Proofs
