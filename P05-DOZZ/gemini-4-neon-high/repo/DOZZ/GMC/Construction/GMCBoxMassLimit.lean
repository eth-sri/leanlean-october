module
public import DOZZ.GMC.Construction.GMCGeneralTiltBasisProxy
public import DOZZ.GMC.Construction.RegularizedGMCExpectedMeasure
import DOZZ.GMC.Construction.ReferenceMeasureFinite
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Distributions ENNReal NNReal

namespace DOZZ.Proofs

public section

theorem regularizedGMC_box_mass_tendstoInMeasure
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ : ℝ)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (i : ℚ × ℚ) :
    TendstoInMeasure P
      (fun r ω => (regularizedGMC P Xc γ r ω (gmcLowerBox i)).toReal) atTop
      (fun ω => (M ω (gmcLowerBox i)).toReal) := by
  let _ := hX.1
  let B := gmcLowerBox i
  have hB : MeasurableSet B := gmcLowerBox_measurableSet i
  let ib : ℂ → ℝ := B.indicator (fun _ => (1 : ℝ))
  have hib : Measurable ib := measurable_const.indicator hB
  let gapInt (n : ℕ) (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal |ib z - gmcLowerBoxApprox i n z|
  have hgapM (n : ℕ) : Measurable (gapInt n) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hib.sub (gmcLowerBoxApprox i n).continuous.measurable))
  have hgap1 (n : ℕ) (z : ℂ) : gapInt n z ≤ 1 := by
    have h := gmcLowerBoxApprox_bounds i n z
    rw [show gapInt n z = ENNReal.ofReal |ib z - gmcLowerBoxApprox i n z| from rfl, ENNReal.ofReal_le_one, abs_le]
    by_cases hz : z ∈ B <;> simp [ib, hz] <;> constructor <;> linarith [h.1, h.2]
  have hrefLim : Tendsto (fun n => ∫⁻ z, gapInt n z ∂gmcReferenceMeasure) atTop (𝓝 0) := by
    refine (by simpa using tendsto_lintegral_of_dominated_convergence (fun _ : ℂ => (1 : ℝ≥0∞)) hgapM
      (fun n => ae_of_all _ (hgap1 n)) (by simpa using gmcReferenceMeasure_univ_ne_top)
      (ae_of_all _ fun z => ?_))
    have hd : Tendsto (fun n => ib z - gmcLowerBoxApprox i n z) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ib z)).sub (gmcLowerBoxApprox_tendsto i z)
    simpa [gapInt] using (ENNReal.continuous_ofReal.tendsto 0).comp hd.abs
  have hcutErr (r : ℝ) (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
      P {ω | ε ≤ |(regularizedGMC P Xc γ r ω B).toReal - ∫ z, gmcLowerBoxApprox i n z ∂regularizedGMC P Xc γ r ω|} ≤
        (∫⁻ z, gapInt n z ∂gmcReferenceMeasure) / ENNReal.ofReal ε := by
    let gap (ω : Ω) : ℝ≥0∞ := ∫⁻ z, gapInt n z ∂regularizedGMC P Xc γ r ω
    have hgapMeas : Measurable gap := (Measure.measurable_lintegral (hgapM n)).comp (regularizedGMC_measurable P X hX Xc hXc γ r)
    have hsub : ∀ᵐ ω ∂P, ε ≤ |(regularizedGMC P Xc γ r ω B).toReal - ∫ z, gmcLowerBoxApprox i n z ∂regularizedGMC P Xc γ r ω| →
        ENNReal.ofReal ε ≤ gap ω := by
      filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ r] with ω hfin hω
      let μ := regularizedGMC P Xc γ r ω
      have hIbI : Integrable ib μ := (@MemLp.of_bound ℂ ℝ _ 1 μ _ hfin ib hib.aestronglyMeasurable 1
        (ae_of_all _ fun z => by by_cases hz : z ∈ B <;> simp [ib, hz])).integrable le_rfl
      have hFI : Integrable (gmcLowerBoxApprox i n) μ := (@MemLp.of_bound ℂ ℝ _ 1 μ _ hfin _
        (gmcLowerBoxApprox i n).continuous.aestronglyMeasurable 1
        (ae_of_all _ fun z => by have h := gmcLowerBoxApprox_bounds i n z; rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [h.1], h.2⟩)).integrable le_rfl
      have hdist : |(μ B).toReal - ∫ z, gmcLowerBoxApprox i n z ∂μ| ≤ (gap ω).toReal := by
        simpa [Real.dist_eq, show ∫ z, ib z ∂μ = (μ B).toReal from integral_indicator_one hB,
          show ∫⁻ z, edist (ib z) (gmcLowerBoxApprox i n z) ∂μ = gap ω from
            lintegral_congr fun z => by simp [gapInt, edist_dist, Real.dist_eq]] using dist_integral_le_lintegral_edist hIbI hFI
      have htop : gap ω ≠ ∞ := ((lintegral_mono (hgap1 n)).trans_lt (by simpa using lt_top_iff_ne_top.mpr (@measure_ne_top ℂ _ μ hfin Set.univ))).ne
      exact (ENNReal.ofReal_le_iff_le_toReal htop).2 (hω.trans hdist)
    calc P {ω | ε ≤ |(regularizedGMC P Xc γ r ω B).toReal - ∫ z, gmcLowerBoxApprox i n z ∂regularizedGMC P Xc γ r ω|}
        ≤ P {ω | ENNReal.ofReal ε ≤ gap ω} := measure_mono_ae hsub
      _ ≤ (∫⁻ ω, gap ω ∂P) / ENNReal.ofReal ε := meas_ge_le_lintegral_div hgapMeas.aemeasurable (ENNReal.ofReal_pos.mpr hε).ne' ENNReal.ofReal_ne_top
      _ = (∫⁻ z, gapInt n z ∂gmcReferenceMeasure) / ENNReal.ofReal ε := by
            rw [regularizedGMC_lintegral_test_eq_reference P X hX Xc hXc γ r _ (hgapM n)]
  have hBase : TendstoInMeasure P (fun n ω => ∫ z, gmcLowerBoxApprox i n z ∂M ω) atTop (fun ω => (M ω B).toReal) := by
    have hm0 : equatorGFFRawDistributionSigma X ≤ mΩ := (measurable_pi_iff.mpr fun g => (hX.2 g).1).comap_le
    refine tendstoInMeasure_of_tendsto_ae (fun n => ?_)
      (ae_of_all _ fun ω => by simpa [Measure.real] using @gmcLowerBoxApprox_integral_tendsto i (M ω) (hM.1 ω))
    obtain ⟨g, hg, hEq⟩ := equatorGFF_GMC_testIntegral_raw_measurable_version_of_IsGMCOf P X hX γ M hM (gmcLowerBoxApprox i n)
    exact ((hg.mono hm0 le_rfl).aemeasurable.congr hEq.symm).aestronglyMeasurable
  obtain ⟨Yc, hYc, hYlim⟩ := hM.2
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  let ε₃ : ℝ := ε / 3
  have hε₃ : 0 < ε₃ := by dsimp [ε₃]; positivity
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  let η : ℝ≥0∞ := min δ 1
  have hηpos : 0 < η := lt_min hδ one_pos
  have hlp : 0 < η / 2 := ENNReal.div_pos hηpos.ne' (by norm_num)
  have hsp : 0 < η / 2 / 2 := ENNReal.div_pos hlp.ne' (by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((ENNReal.tendsto_nhds_zero.mp hrefLim (η / 2 / 2 * ENNReal.ofReal ε₃) (by positivity)).and
     (ENNReal.tendsto_nhds_zero.mp ((tendstoInMeasure_iff_norm.mp hBase) ε₃ hε₃) (η / 2 / 2) hsp))
  have hConvN : TendstoInMeasure P (fun r ω => ∫ z, gmcLowerBoxApprox i N z ∂regularizedGMC P Xc γ r ω) atTop
      (fun ω => ∫ z, gmcLowerBoxApprox i N z ∂M ω) :=
    TendstoInMeasure.congr (fun r => (regularizedGMC_ae_eq_of_circleAverage P X hX Xc Yc hXc hYc γ r).mono fun _ h => by rw [h])
      (Eventually.of_forall fun _ => rfl) (hYlim (gmcLowerBoxApprox i N))
  filter_upwards [ENNReal.tendsto_nhds_zero.mp ((tendstoInMeasure_iff_norm.mp hConvN) ε₃ hε₃) (η / 2) hlp] with r hr
  have htri : {ω | ε ≤ ‖(regularizedGMC P Xc γ r ω B).toReal - (M ω B).toReal‖} ⊆
      {ω | ε₃ ≤ ‖(regularizedGMC P Xc γ r ω B).toReal - ∫ z, gmcLowerBoxApprox i N z ∂regularizedGMC P Xc γ r ω‖} ∪
      ({ω | ε₃ ≤ ‖(∫ z, gmcLowerBoxApprox i N z ∂regularizedGMC P Xc γ r ω) - ∫ z, gmcLowerBoxApprox i N z ∂M ω‖} ∪
       {ω | ε₃ ≤ ‖(∫ z, gmcLowerBoxApprox i N z ∂M ω) - (M ω B).toReal‖}) := fun ω hω => by
    by_contra hnot
    have h1 : ‖(regularizedGMC P Xc γ r ω B).toReal - ∫ z, gmcLowerBoxApprox i N z ∂regularizedGMC P Xc γ r ω‖ < ε₃ := not_le.1 fun h => hnot (Or.inl h)
    have h2 : ‖(∫ z, gmcLowerBoxApprox i N z ∂regularizedGMC P Xc γ r ω) - ∫ z, gmcLowerBoxApprox i N z ∂M ω‖ < ε₃ := not_le.1 fun h => hnot (Or.inr (Or.inl h))
    have h3 : ‖(∫ z, gmcLowerBoxApprox i N z ∂M ω) - (M ω B).toReal‖ < ε₃ := not_le.1 fun h => hnot (Or.inr (Or.inr h))
    have hle := (abs_sub_le (regularizedGMC P Xc γ r ω B).toReal (∫ z, gmcLowerBoxApprox i N z ∂regularizedGMC P Xc γ r ω) (M ω B).toReal).trans
      (add_le_add_right (abs_sub_le _ (∫ z, gmcLowerBoxApprox i N z ∂M ω) _) _)
    simp only [Real.norm_eq_abs] at hω h1 h2 h3
    linarith
  have hce : P {ω | ε₃ ≤ ‖(regularizedGMC P Xc γ r ω B).toReal - ∫ z, gmcLowerBoxApprox i N z ∂regularizedGMC P Xc γ r ω‖} ≤ η / 2 / 2 := by
    simpa [Real.norm_eq_abs] using (hcutErr r N ε₃ hε₃).trans
      ((ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hε₃).ne' ENNReal.ofReal_ne_top).2 (hN N le_rfl).1)
  calc P {ω | ε ≤ ‖(regularizedGMC P Xc γ r ω B).toReal - (M ω B).toReal‖}
      ≤ η / 2 / 2 + (η / 2 + η / 2 / 2) :=
        (measure_mono htri).trans <| (measure_union_le _ _).trans <|
          (add_le_add_right (measure_union_le _ _) _).trans (add_le_add hce (add_le_add hr (hN N le_rfl).2))
    _ = (η / 2 / 2 + η / 2 / 2) + η / 2 := by ac_rfl
    _ = η := by rw [ENNReal.add_halves, ENNReal.add_halves]
    _ ≤ δ := min_le_left _ _

end
end DOZZ.Proofs
