/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Construction.GMCGeneralTiltBasisProxy

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped Distributions _root_.ENNReal _root_.NNReal

section

def gmcLowerBoxApproxGapIntegrand (i : ℚ × ℚ) (n : ℕ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal |(gmcLowerBox i).indicator (fun _ => (1 : ℝ)) z - gmcLowerBoxApprox i n z|

/-- The reference expectation of the absolute error between a lower-box indicator and its
continuous ramp tends to zero. -/
theorem gmcLowerBoxApprox_referenceGap_tendsto (i : ℚ × ℚ) :
    Tendsto (fun n => ∫⁻ z, gmcLowerBoxApproxGapIntegrand i n z
      ∂gmcReferenceMeasure) atTop (𝓝 0) := by
  have hmeas : ∀ n, Measurable (gmcLowerBoxApproxGapIntegrand i n) := by
    intro n
    apply ENNReal.measurable_ofReal.comp
    have hs : MeasurableSet (gmcLowerBox i) := gmcLowerBox_measurableSet i
    have hI : Measurable ((gmcLowerBox i).indicator (fun _ : ℂ => (1 : ℝ))) :=
      measurable_const.indicator hs
    exact continuous_abs.measurable.comp
      (hI.sub (gmcLowerBoxApprox i n).continuous.measurable)
  have hbound : ∀ n, ∀ᵐ z ∂gmcReferenceMeasure,
      gmcLowerBoxApproxGapIntegrand i n z ≤ 1 := by
    intro n
    filter_upwards [] with z
    have h := gmcLowerBoxApprox_bounds i n z
    have hpos : 0 ≤ (gmcLowerBoxApprox i n) z := by
      simpa [gmcLowerBoxApprox] using h.1
    have hle : (gmcLowerBoxApprox i n) z ≤ 1 := by
      simpa [gmcLowerBoxApprox] using h.2
    change ENNReal.ofReal
      |(gmcLowerBox i).indicator (fun _ => (1 : ℝ)) z - (gmcLowerBoxApprox i n) z| ≤ 1
    rw [ENNReal.ofReal_le_one, abs_le]
    by_cases hz : z ∈ gmcLowerBox i
    · simp [Set.indicator, hz]
      exact ⟨by linarith [hle], by linarith [hpos]⟩
    · simp [Set.indicator, hz]
      exact ⟨by linarith [hpos], by linarith [hle]⟩
  have hfinite : ∫⁻ z : ℂ, (1 : ℝ≥0∞) ∂gmcReferenceMeasure ≠ ∞ := by
    simpa using gmcReferenceMeasure_univ_ne_top
  have hlim : ∀ᵐ z ∂gmcReferenceMeasure,
      Tendsto (fun n => gmcLowerBoxApproxGapIntegrand i n z) atTop (𝓝 0) := by
    apply ae_of_all
    intro z
    change Tendsto (fun n => ENNReal.ofReal
      |(gmcLowerBox i).indicator (fun _ => (1 : ℝ)) z -
        gmcLowerBoxApprox i n z|) atTop (𝓝 0)
    have hfn := gmcLowerBoxApprox_tendsto i z
    let c : ℝ := (gmcLowerBox i).indicator (fun _ => (1 : ℝ)) z
    have hdiff : Tendsto (fun n => c - (gmcLowerBoxApprox i n) z) atTop (𝓝 0) := by
      have hc : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
      have h := hc.sub hfn
      simpa [c] using h
    have habs : Tendsto (fun n => |c - (gmcLowerBoxApprox i n) z|) atTop (𝓝 0) := by
      simpa using hdiff.abs
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp habs
    convert h using 1
    · funext n
      rfl
    · simp
  simpa using tendsto_lintegral_of_dominated_convergence
    (fun _ : ℂ => (1 : ℝ≥0∞)) hmeas hbound hfinite hlim

/-- Markov's inequality bounds the cutoff discrepancy from a lower-box ramp by its exact
reference expectation. -/
theorem regularizedGMC_lowerBoxApprox_error_le_reference
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ)
    (i : ℚ × ℚ) (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    P {ω | ε ≤ |(regularizedGMC P Xc γ r ω (gmcLowerBox i)).toReal -
      ∫ z, gmcLowerBoxApprox i n z ∂regularizedGMC P Xc γ r ω|} ≤
      (∫⁻ z, gmcLowerBoxApproxGapIntegrand i n z ∂gmcReferenceMeasure) /
        ENNReal.ofReal ε := by
  let B := gmcLowerBox i
  let f : ℂ → ℝ := gmcLowerBoxApprox i n
  let ib : ℂ → ℝ := B.indicator (fun _ => (1 : ℝ))
  let φ : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal |ib z - f z|
  let gap : Ω → ℝ≥0∞ := fun ω => ∫⁻ z, φ z ∂regularizedGMC P Xc γ r ω
  let _ := hX.1
  have hB : MeasurableSet B := by
    simpa [B] using gmcLowerBox_measurableSet i
  have hib : Measurable ib := measurable_const.indicator hB
  have hφ : Measurable φ := by
    dsimp [φ, ib, f]
    exact ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp
        (hib.sub (gmcLowerBoxApprox i n).continuous.measurable))
  have hμ : Measurable (fun ω => regularizedGMC P Xc γ r ω) :=
    regularizedGMC_measurable P X hX Xc hXc γ r
  have hgapMeas : Measurable gap :=
    (Measure.measurable_lintegral hφ).comp hμ
  have hgapExp : ∫⁻ ω, gap ω ∂P = ∫⁻ z, φ z ∂gmcReferenceMeasure := by
    simpa [gap, φ] using
      regularizedGMC_lintegral_test_eq_reference P X hX Xc hXc γ r φ hφ
  have hphiBound : ∀ z, φ z ≤ 1 := by
    intro z
    have h := gmcLowerBoxApprox_bounds i n z
    have hpos : 0 ≤ f z := by simpa [f, gmcLowerBoxApprox] using h.1
    have hle : f z ≤ 1 := by simpa [f, gmcLowerBoxApprox] using h.2
    change ENNReal.ofReal |ib z - f z| ≤ 1
    rw [ENNReal.ofReal_le_one, abs_le]
    by_cases hz : z ∈ B
    · simp [ib, hz]
      constructor <;> linarith
    · simp [ib, hz]
      constructor <;> linarith
  have hfinite : ∀ᵐ ω ∂P, IsFiniteMeasure (regularizedGMC P Xc γ r ω) :=
    regularizedGMC_finite_ae P X hX Xc hXc γ r
  have hEventSub : ∀ᵐ ω ∂P,
      ε ≤ |(regularizedGMC P Xc γ r ω B).toReal -
        ∫ z, f z ∂regularizedGMC P Xc γ r ω| → ENNReal.ofReal ε ≤ gap ω := by
    filter_upwards [hfinite] with ω hfin hω
    let μ : Measure ℂ := regularizedGMC P Xc γ r ω
    have hIbMem : MemLp ib 1 μ := by
      have hbd : ∀ᵐ z ∂μ, ‖ib z‖ ≤ 1 := by
        filter_upwards [] with z
        by_cases hz : z ∈ B <;> simp [ib, hz]
      exact @MemLp.of_bound ℂ ℝ _ 1 μ _ hfin ib hib.aestronglyMeasurable 1 hbd
    have hFMem : MemLp f 1 μ := by
      have hbd : ∀ᵐ z ∂μ, ‖f z‖ ≤ 1 := by
        filter_upwards [] with z
        have h := gmcLowerBoxApprox_bounds i n z
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · have h0 : 0 ≤ f z := by simpa [f, gmcLowerBoxApprox] using h.1
          linarith
        · exact (by simpa [f, gmcLowerBoxApprox] using h.2)
      exact @MemLp.of_bound ℂ ℝ _ 1 μ _ hfin f
        (gmcLowerBoxApprox i n).continuous.aestronglyMeasurable 1 hbd
    have hIbInt : ∫ z, ib z ∂μ = (μ B).toReal := by
      change ∫ z, B.indicator 1 z ∂μ = μ.real B
      exact integral_indicator_one hB
    have hGapEq : ∫⁻ z, edist (ib z) (f z) ∂μ = gap ω := by
      apply lintegral_congr
      intro z
      simp [φ, edist_dist, Real.dist_eq, ib, f]
    have hdist : dist ((μ B).toReal) (∫ z, f z ∂μ) ≤ (gap ω).toReal := by
      rw [← hIbInt, ← hGapEq]
      exact dist_integral_le_lintegral_edist
        (hIbMem.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 1))
        (hFMem.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 1))
    have hdist' : |(μ B).toReal - ∫ z, f z ∂μ| ≤ (gap ω).toReal := by
      simpa [Real.dist_eq] using hdist
    have hgapTop : gap ω ≠ ∞ := by
      apply ne_of_lt
      calc
        gap ω ≤ ∫⁻ z, (1 : ℝ≥0∞) ∂μ := by
          apply lintegral_mono
          exact hphiBound
        _ = μ Set.univ := by simp
        _ < ∞ := lt_top_iff_ne_top.mpr (@measure_ne_top ℂ _ μ hfin Set.univ)
    have hεgap : ε ≤ (gap ω).toReal := hω.trans hdist'
    exact (ENNReal.ofReal_le_iff_le_toReal hgapTop).2 hεgap
  have hMarkov : P {ω | ENNReal.ofReal ε ≤ gap ω} ≤
      (∫⁻ ω, gap ω ∂P) / ENNReal.ofReal ε := by
    apply meas_ge_le_lintegral_div hgapMeas.aemeasurable
    · exact (ENNReal.ofReal_pos.mpr hε).ne'
    · exact ENNReal.ofReal_ne_top
  calc
    P {ω | ε ≤ |(regularizedGMC P Xc γ r ω B).toReal -
        ∫ z, f z ∂regularizedGMC P Xc γ r ω|} ≤
        P {ω | ENNReal.ofReal ε ≤ gap ω} := measure_mono_ae hEventSub
    _ ≤ (∫⁻ ω, gap ω ∂P) / ENNReal.ofReal ε := hMarkov
    _ = (∫⁻ z, φ z ∂gmcReferenceMeasure) / ENNReal.ofReal ε := by rw [hgapExp]
    _ = _ := by simp [φ, ib, f, B, gmcLowerBoxApproxGapIntegrand]

/-- Bounded-continuous lower-box ramp integrals of an IsGMCOf limit converge in measure to the
real box mass. -/
theorem testIntegral_boxApprox_tendstoInMeasure
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (i : ℚ × ℚ) :
    TendstoInMeasure P (fun n ω => ∫ z, gmcLowerBoxApprox i n z ∂M ω) atTop
      (fun ω => (M ω (gmcLowerBox i)).toReal) := by
  let _ := hX.1
  have hFmeas (n : ℕ) : AEMeasurable
      (fun ω => ∫ z, gmcLowerBoxApprox i n z ∂M ω) P := by
    obtain ⟨g, hg, hEq⟩ :=
      equatorGFF_GMC_testIntegral_raw_measurable_version_of_IsGMCOf
        P X hX γ M hM (gmcLowerBoxApprox i n)
    have hg' := hg.mono (measurable_pi_iff.mpr (fun g => (hX.2 g).1)).comap_le le_rfl
    exact hg'.aemeasurable.congr hEq.symm
  exact tendstoInMeasure_of_tendsto_ae
    (fun n => (hFmeas n).aestronglyMeasurable) (by
      apply ae_of_all
      intro ω
      simpa [Measure.real] using @gmcLowerBoxApprox_integral_tendsto i (M ω) (hM.1 ω))

/-- For any circle-average witness, cutoff mass on a rational lower box converges in measure
to the corresponding mass of an IsGMCOf limit. -/
theorem regularizedGMC_box_mass_tendstoInMeasure
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ : ℝ)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (i : ℚ × ℚ) :
    TendstoInMeasure P
      (fun r ω => (regularizedGMC P Xc γ r ω (gmcLowerBox i)).toReal) atTop
      (fun ω => (M ω (gmcLowerBox i)).toReal) := by
  let _ := hX.1
  obtain ⟨Yc, hYc, hYlim⟩ := hM.2
  have hConvTest (f : BoundedContinuousFunction ℂ ℝ) :
      TendstoInMeasure P
        (fun r ω => ∫ z, f z ∂regularizedGMC P Xc γ r ω) atTop
        (fun ω => ∫ z, f z ∂M ω) := by
    have hcut (r : ℝ) :
        (fun ω => ∫ z, f z ∂regularizedGMC P Xc γ r ω) =ᵐ[P]
          fun ω => ∫ z, f z ∂regularizedGMC P Yc γ r ω := by
      filter_upwards [regularizedGMC_ae_eq_of_circleAverage
        P X hX Xc Yc hXc hYc γ r] with ω hω
      rw [hω]
    exact TendstoInMeasure.congr (fun r => (hcut r).symm)
      (Filter.Eventually.of_forall fun _ => rfl) (hYlim f)
  have hεevent (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun r => P {ω | ε ≤ |(regularizedGMC P Xc γ r ω
          (gmcLowerBox i)).toReal - (M ω (gmcLowerBox i)).toReal|})
        atTop (𝓝 0) := by
    let ε₃ := ε / 3
    have hε₃ : 0 < ε₃ := by positivity
    let den := ENNReal.ofReal ε₃
    have hden0 : den ≠ 0 := (ENNReal.ofReal_pos.mpr hε₃).ne'
    have hdenTop : den ≠ ∞ := ENNReal.ofReal_ne_top
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    let η := min δ 1
    have hηpos : 0 < η := by exact lt_min hδ one_pos
    let large := η / 2
    let small := large / 2
    have hlargepos : 0 < large := by
      exact ENNReal.div_pos hηpos.ne' (by norm_num)
    have hsmallpos : 0 < small := by
      exact ENNReal.div_pos hlargepos.ne' (by norm_num)
    have hhalf (a : ℝ≥0∞) : a / 2 + a / 2 = a := by
      simpa using ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)
    have hRefEventual := ENNReal.tendsto_nhds_zero.mp
        (gmcLowerBoxApprox_referenceGap_tendsto i) (small * den) (by positivity)
    have hBaseEventTendsto :=
      (tendstoInMeasure_iff_norm.mp (testIntegral_boxApprox_tendstoInMeasure P X hX γ M hM i)) ε₃ hε₃
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hRefEventual.and (ENNReal.tendsto_nhds_zero.mp hBaseEventTendsto small hsmallpos))
    let n := N
    have hnRef := (hN N le_rfl).1
    have hnBase := (hN N le_rfl).2
    have hcutError : ∀ r : ℝ,
        P {ω | ε₃ ≤ ‖(regularizedGMC P Xc γ r ω (gmcLowerBox i)).toReal -
          ∫ z, gmcLowerBoxApprox i n z ∂regularizedGMC P Xc γ r ω‖} ≤ small := by
      intro r
      simpa [den, Real.norm_eq_abs] using (regularizedGMC_lowerBoxApprox_error_le_reference
        P X hX Xc hXc γ r i n ε₃ hε₃).trans ((ENNReal.div_le_iff hden0 hdenTop).2 hnRef)
    have hmidEventual :=
      ENNReal.tendsto_nhds_zero.mp ((tendstoInMeasure_iff_norm.mp
        (hConvTest (gmcLowerBoxApprox i n))) ε₃ hε₃) large hlargepos
    have htri (r : ℝ) :
        {ω | ε ≤ ‖(regularizedGMC P Xc γ r ω (gmcLowerBox i)).toReal -
          (M ω (gmcLowerBox i)).toReal‖} ⊆
        {ω | ε₃ ≤ ‖(regularizedGMC P Xc γ r ω (gmcLowerBox i)).toReal -
          ∫ z, gmcLowerBoxApprox i n z ∂regularizedGMC P Xc γ r ω‖} ∪
        ({ω | ε₃ ≤ ‖(∫ z, gmcLowerBoxApprox i n z
          ∂regularizedGMC P Xc γ r ω) -
          (∫ z, gmcLowerBoxApprox i n z ∂M ω)‖} ∪
         {ω | ε₃ ≤ ‖(∫ z, gmcLowerBoxApprox i n z ∂M ω) -
          (M ω (gmcLowerBox i)).toReal‖}) := by
      intro ω hω
      by_contra hnot
      have h₁ : ¬ ε₃ ≤ ‖(regularizedGMC P Xc γ r ω (gmcLowerBox i)).toReal -
          ∫ z, gmcLowerBoxApprox i n z ∂regularizedGMC P Xc γ r ω‖ := by
        intro h
        exact hnot (Or.inl h)
      have h₂ : ¬ ε₃ ≤ ‖(∫ z, gmcLowerBoxApprox i n z
          ∂regularizedGMC P Xc γ r ω) -
          (∫ z, gmcLowerBoxApprox i n z ∂M ω)‖ := by
        intro h
        exact hnot (Or.inr (Or.inl h))
      have h₃ : ¬ ε₃ ≤ ‖(∫ z, gmcLowerBoxApprox i n z ∂M ω) -
          (M ω (gmcLowerBox i)).toReal‖ := by
        intro h
        exact hnot (Or.inr (Or.inr h))
      have htri₁ := abs_sub_le
        ((regularizedGMC P Xc γ r ω (gmcLowerBox i)).toReal)
        (∫ z, gmcLowerBoxApprox i n z ∂regularizedGMC P Xc γ r ω)
        ((M ω (gmcLowerBox i)).toReal)
      have htri₂ := abs_sub_le
        (∫ z, gmcLowerBoxApprox i n z ∂regularizedGMC P Xc γ r ω)
        (∫ z, gmcLowerBoxApprox i n z ∂M ω)
        ((M ω (gmcLowerBox i)).toReal)
      have hsmall₁ :=
        lt_of_not_ge h₁
      have hsmall₂ := lt_of_not_ge h₂
      have hsmall₃ := lt_of_not_ge h₃
      dsimp [ε₃] at hsmall₁ hsmall₂ hsmall₃
      have hsplit : ε₃ + (ε₃ + ε₃) = ε := by
        ring
      have hfinal :
          ‖(regularizedGMC P Xc γ r ω (gmcLowerBox i)).toReal -
              (M ω (gmcLowerBox i)).toReal‖ < ε := by
        exact lt_of_le_of_lt (htri₁.trans (add_le_add_right htri₂ _)) (by linarith)
      change ε ≤ _ at hω
      exact (not_lt_of_ge hω) hfinal
    filter_upwards [hmidEventual] with r hr
    have hMeasure :
        P {ω | ε ≤ ‖(regularizedGMC P Xc γ r ω (gmcLowerBox i)).toReal -
          (M ω (gmcLowerBox i)).toReal‖} ≤ small + (large + small) := by
      refine le_trans (measure_mono (htri r)) ?_
      exact le_trans ((measure_union_le _ _).trans
        (add_le_add_right (measure_union_le _ _) _)) (add_le_add (hcutError r) (add_le_add hr hnBase))
    trans η
    · refine le_of_le_of_eq hMeasure ?_
      calc
        small + (large + small) = (small + small) + large := by ac_rfl
        _ = large + large := by rw [show small + small = large by
                                  exact hhalf _]
        _ = η := by
          exact hhalf η
    bound
  rwa [tendstoInMeasure_iff_norm]

end

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped BoundedContinuousFunction Distributions _root_.ENNReal _root_.NNReal

section

/-- The reference integrand for the error between a rational lower-box indicator and its ramp,
weighted by a nonnegative bounded continuous function. -/
def gmcWeightedLowerBoxRampGapIntegrand
    (i : ℚ × ℚ) (n : ℕ) (w : BoundedContinuousFunction ℂ ℝ)
    (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal
    (|(gmcLowerBox i).indicator (fun _ => (1 : ℝ)) z - gmcLowerBoxApprox i n z| * w z)

/-- The weighted reference expectation of the lower-box ramp error tends to zero. -/
theorem gmcWeightedLowerBoxRamp_referenceGap_tendsto
    (i : ℚ × ℚ) (w : BoundedContinuousFunction ℂ ℝ)
    (hw : ∀ z, 0 ≤ w z) :
    Tendsto (fun n => ∫⁻ z, gmcWeightedLowerBoxRampGapIntegrand i n w z
      ∂gmcReferenceMeasure) atTop (𝓝 0) := by
  have hmeas : ∀ n, Measurable (gmcWeightedLowerBoxRampGapIntegrand i n w) := by
    intro n
    apply ENNReal.measurable_ofReal.comp
    have hs : MeasurableSet (gmcLowerBox i) := gmcLowerBox_measurableSet i
    exact (continuous_abs.measurable.comp
      ((measurable_const.indicator hs).sub (gmcLowerBoxApprox i n).continuous.measurable)).mul
      w.continuous.measurable
  have hbound : ∀ n, ∀ᵐ z ∂gmcReferenceMeasure,
      gmcWeightedLowerBoxRampGapIntegrand i n w z ≤ ENNReal.ofReal ‖w‖ := by
    intro n
    filter_upwards [] with z
    have h := gmcLowerBoxApprox_bounds i n z
    have hpos : 0 ≤ gmcLowerBoxApprox i n z := by
      exact h.1
    have hle : gmcLowerBoxApprox i n z ≤ 1 := by
      exact h.2
    have hgap : |(gmcLowerBox i).indicator (fun _ => 1) z -
        gmcLowerBoxApprox i n z| ≤ 1 := by
      rw [abs_le]
      by_cases hz : z ∈ gmcLowerBox i
      · simp [Set.indicator, hz]
        exact ⟨by linarith, by linarith⟩
      · simp [Set.indicator, hz]
        exact ⟨by linarith, by linarith⟩
    have hwle : w z ≤ ‖w‖ := by
      refine le_of_eq_of_le (abs_of_nonneg (hw z)).symm ?_
      exact le_of_eq_of_le (Real.norm_eq_abs _).symm (w.norm_coe_le_norm z)
    rw [gmcWeightedLowerBoxRampGapIntegrand, ENNReal.ofReal_mul (abs_nonneg _)]
    refine le_of_le_of_eq (mul_le_mul (ENNReal.ofReal_le_ofReal hgap) (ENNReal.ofReal_le_ofReal hwle)
      (by positivity) (by positivity)) ?_
    simp
  have hfinite : ∫⁻ z : ℂ, ENNReal.ofReal ‖w‖ ∂gmcReferenceMeasure ≠ ∞ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top gmcReferenceMeasure_univ_ne_top
  have hlim : ∀ᵐ z ∂gmcReferenceMeasure,
      Tendsto (gmcWeightedLowerBoxRampGapIntegrand i · w z) atTop (𝓝 0) := by
    apply ae_of_all
    intro z
    have hfn := gmcLowerBoxApprox_tendsto i z
    let b : ℝ := (gmcLowerBox i).indicator (fun _ => 1) z
    have hdiff : Tendsto (b - gmcLowerBoxApprox i · z) atTop (𝓝 0) := by
      have hb : Tendsto (fun _ : ℕ => b) atTop (𝓝 b) := tendsto_const_nhds
      have h := hb.sub hfn
      simpa [b] using h
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa using hdiff.abs.mul_const (w z))
    convert h using 1
    · rfl
    · simp
  simpa using tendsto_lintegral_of_dominated_convergence
    _ hmeas hbound hfinite hlim

/-- Markov's inequality controls the weighted cutoff box-mass error by the weighted reference
ramp error. -/
theorem regularizedGMC_weightedLowerBoxApprox_error_le_reference
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ r : ℝ) (i : ℚ × ℚ) (n : ℕ)
    (w : BoundedContinuousFunction ℂ ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    P {ω | ε ≤ |((regularizedGMC P Xc γ r ω).withDensity
      (fun z => ENNReal.ofReal (w z)) (gmcLowerBox i)).toReal -
      ∫ z, gmcLowerBoxApprox i n z ∂(regularizedGMC P Xc γ r ω).withDensity
        (fun z => ENNReal.ofReal (w z))|} ≤
      (∫⁻ z, gmcWeightedLowerBoxRampGapIntegrand i n w z ∂gmcReferenceMeasure) /
        ENNReal.ofReal ε := by
  let B := gmcLowerBox i
  let f : ℂ → ℝ := gmcLowerBoxApprox i n
  let ib := B.indicator (fun _ => (1 : ℝ))
  let W : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (w z)
  let φ : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal |ib z - f z|
  let μ : Ω → Measure ℂ := fun ω => regularizedGMC P Xc γ r ω
  let ν : Ω → Measure ℂ := fun ω => (μ ω).withDensity W
  let gap : Ω → ℝ≥0∞ := fun ω => ∫⁻ z, φ z ∂ν ω
  let _ := hX.1
  have hB := gmcLowerBox_measurableSet i
  have hib : Measurable ib := measurable_const.indicator hB
  have hW := ENNReal.measurable_ofReal.comp w.continuous.measurable
  have hφ : Measurable φ := by
    exact ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp
        (hib.sub (gmcLowerBoxApprox i n).continuous.measurable))
  have hν : Measurable ν := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have hEval : (ν · A) =
        fun ω => ∫⁻ z, A.indicator W z ∂μ ω := by
      funext ω
      rw [withDensity_apply W hA, ← lintegral_indicator hA]
    exact hEval ▸ (Measure.measurable_lintegral (Measurable.indicator hW hA)).comp (regularizedGMC_measurable P X hX Xc hXc γ r)
  have hgapMeas := (Measure.measurable_lintegral hφ).comp hν
  have hWtotal : ∫⁻ z, W z ∂gmcReferenceMeasure ≠ ∞ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (lintegral_mono (by
      intro z
      apply ENNReal.ofReal_le_ofReal
      calc
        w z ≤ |w z| := le_abs_self _
        _ = ‖w z‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖w‖ := w.norm_coe_le_norm z)) ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_top_iff_ne_top.mpr gmcReferenceMeasure_univ_ne_top)
  have htotal : ∫⁻ ω, ν ω Set.univ ∂P = ∫⁻ z, W z ∂gmcReferenceMeasure := by
    trans ∫⁻ ω, ∫⁻ z, W z ∂μ ω ∂P
    · apply lintegral_congr
      intro ω
      simp [ν, μ, withDensity_apply]
    simpa [μ] using regularizedGMC_lintegral_test_eq_reference
      P X hX Xc hXc γ r W hW
  have hmassMeas : Measurable (fun ω => ν ω Set.univ) :=
    (Measure.measurable_coe MeasurableSet.univ).comp hν
  have hfinite : ∀ᵐ ω ∂P, IsFiniteMeasure (ν ω) := by
    filter_upwards [ae_lt_top hmassMeas (by exact htotal ▸ hWtotal)] with ω hω
    exact ⟨hω⟩
  have hEventSub : ∀ᵐ ω ∂P,
      ε ≤ |(ν ω B).toReal - ∫ z, f z ∂ν ω| → ENNReal.ofReal ε ≤ gap ω := by
    filter_upwards [hfinite] with ω hfin hω
    let κ := ν ω
    have hIbMem : MemLp ib 1 κ := by
      have hbd : ∀ᵐ z ∂κ, ‖ib z‖ ≤ 1 := by
        filter_upwards [] with z
        by_cases hz : z ∈ B <;> simp [ib, hz]
      exact @MemLp.of_bound ℂ ℝ _ 1 κ _ hfin ib hib.aestronglyMeasurable 1 hbd
    have hFMem : MemLp f 1 κ := by
      exact @MemLp.of_bound ℂ ℝ _ 1 κ _ hfin f
        (gmcLowerBoxApprox i n).continuous.aestronglyMeasurable 1 (by
          filter_upwards [] with z
          have h := gmcLowerBoxApprox_bounds i n z
          rw [Real.norm_eq_abs, abs_le]
          constructor
          · have h0 : 0 ≤ f z := by exact h.1
            linarith
          · exact (by exact h.2))
    have hIbInt : ∫ z, ib z ∂κ = (κ B).toReal := by
      exact integral_indicator_one hB
    have hdist : dist (κ B).toReal (∫ z, f z ∂κ) ≤ (gap ω).toReal := by
      rw [← hIbInt]
      convert dist_integral_le_lintegral_edist
        (hIbMem.integrable (by norm_num))
        (hFMem.integrable (by norm_num)) using 2
      symm
      apply lintegral_congr
      intro z
      simp [φ, edist_dist, Real.dist_eq, ib, f]
    have hdist' : |(κ B).toReal - ∫ z, f z ∂κ| ≤ (gap ω).toReal := by
      assumption
    have hgapTop : gap ω ≠ ∞ := by
      apply ne_of_lt
      calc
        gap ω ≤ ∫⁻ z, (1 : ℝ≥0∞) ∂κ := by
          apply lintegral_mono
          intro z
          have h := gmcLowerBoxApprox_bounds i n z
          have hpos : 0 ≤ f z := by exact h.1
          have hle : f z ≤ 1 := by exact h.2
          rw [ENNReal.ofReal_le_one, abs_le]
          by_cases hz : z ∈ B
          · simp [ib, hz]
            exact ⟨by linarith, by linarith⟩
          · simp [ib, hz]
            exact ⟨by linarith, by linarith⟩
        _ = κ Set.univ := by simp
      exact lt_top_iff_ne_top.mpr (@measure_ne_top ℂ _ κ hfin Set.univ)
    exact (ENNReal.ofReal_le_iff_le_toReal hgapTop).2 (hω.trans hdist')
  refine le_trans (measure_mono_ae hEventSub) ?_
  conv_rhs => arg 1; equals ∫⁻ ω, gap ω ∂P =>
    /- Exact cutoff intensity identifies the expected weighted ramp error with its reference
integral. -/
    have regularizedGMC_weightedLowerBoxRamp_gap_expectation :
        ∫⁻ ω, ∫⁻ z,
            ENNReal.ofReal |(gmcLowerBox i).indicator (fun _ => (1 : ℝ)) z -
              gmcLowerBoxApprox i n z|
            ∂(regularizedGMC P Xc γ r ω).withDensity (fun z => ENNReal.ofReal (w z)) ∂P =
          ∫⁻ z, gmcWeightedLowerBoxRampGapIntegrand i n w z ∂gmcReferenceMeasure := by
      let W : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (w z)
      let φ : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal
        |(gmcLowerBox i).indicator (fun _ => 1) z - gmcLowerBoxApprox i n z|
      have hW := ENNReal.measurable_ofReal.comp w.continuous.measurable
      have hφ : Measurable φ := by
        apply ENNReal.measurable_ofReal.comp
        exact continuous_abs.measurable.comp
          ((measurable_const.indicator (gmcLowerBox_measurableSet i)).sub (gmcLowerBoxApprox i n).continuous.measurable)
      let μ : Ω → Measure ℂ := fun ω => regularizedGMC P Xc γ r ω
      let ψ : ℂ → ℝ≥0∞ := fun z => W z * φ z
      trans ∫⁻ z, ψ z ∂gmcReferenceMeasure
      · refine Eq.trans ?_ (regularizedGMC_lintegral_test_eq_reference P X hX Xc hXc γ r ψ (hW.mul hφ))
        apply lintegral_congr
        intro ω
        exact lintegral_withDensity_eq_lintegral_mul _ hW hφ
      apply lintegral_congr
      intro z
      simp [ψ, W, φ, gmcWeightedLowerBoxRampGapIntegrand, ENNReal.ofReal_mul (abs_nonneg _)]
      ac_rfl
    symm
    simpa [gap, ν, μ, φ] using
      regularizedGMC_weightedLowerBoxRamp_gap_expectation
  apply meas_ge_le_lintegral_div hgapMeas.aemeasurable
  · positivity
  · exact ENNReal.ofReal_ne_top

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
  let W : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (w z)
  let μr : ℝ → Ω → Measure ℂ := fun r ω => regularizedGMC P Xc γ r ω
  let νr : ℝ → Ω → Measure ℂ := fun r ω => (μr r ω).withDensity W
  let ν : Ω → Measure ℂ := fun ω => (M ω).withDensity W
  have hW : Measurable W := ENNReal.measurable_ofReal.comp w.continuous.measurable
  have hWlt (μ : Measure ℂ) : ∀ᵐ z ∂μ, W z < ∞ := by
    filter_upwards [] with z
    exact ENNReal.ofReal_lt_top
  have hWbound : ∀ z, W z ≤ ENNReal.ofReal ‖w‖ := by
    intro z
    apply ENNReal.ofReal_le_ofReal
    refine le_of_eq_of_le (abs_of_nonneg (hw z)).symm ?_
    exact le_of_eq_of_le (Real.norm_eq_abs _).symm (w.norm_coe_le_norm z)
  have hWint (μ : Measure ℂ) (hμ : IsFiniteMeasure μ) :
      ∫⁻ z, W z ∂μ ≠ ∞ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (lintegral_mono hWbound) ?_
    rw [lintegral_const]
    finiteness
  have hWfinite (μ : Measure ℂ) (hμ : IsFiniteMeasure μ) : IsFiniteMeasure (μ.withDensity W) :=
    isFiniteMeasure_withDensity (hWint μ hμ)
  have hIntEq (μ : Measure ℂ) (f : BoundedContinuousFunction ℂ ℝ) :
      ∫ z, f z ∂μ.withDensity W = ∫ z, (w * f) z ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul hW (hWlt μ) f]
    apply integral_congr_ae
    filter_upwards [] with z
    simp [W, ENNReal.toReal_ofReal (hw z), smul_eq_mul]
  have heval : Measurable (fun ω => fun g : TestFn => X ω g) :=
    measurable_pi_iff.mpr (fun g => (hX.2 g).1)
  have hm0 : equatorGFFRawDistributionSigma X ≤ mΩ := by
    exact heval.comap_le
  have hBaseTest : TendstoInMeasure P
      (fun n ω => ∫ z, gmcLowerBoxApprox i n z ∂ν ω) atTop
      (fun ω => (ν ω B).toReal) := by
    have hseq : ∀ n, ∃ g : Ω → ℝ,
        Measurable[equatorGFFRawDistributionSigma X] g ∧
        (fun ω => ∫ z, (w * gmcLowerBoxApprox i n) z ∂M ω) =ᵐ[P] g := by
      intro n
      exact equatorGFF_GMC_testIntegral_raw_measurable_version_of_IsGMCOf
        P X hX γ M hM _
    choose g hgmeas hgae using hseq
    have hFmeas (n : ℕ) : AEMeasurable
        (fun ω => ∫ z, gmcLowerBoxApprox i n z ∂ν ω) P := by
      have hEq' : (fun ω => ∫ z, gmcLowerBoxApprox i n z ∂ν ω) =ᵐ[P] g n := by
        filter_upwards [hgae n] with ω hω
        rw [hIntEq]
        exact hω
      exact ((hgmeas n).mono hm0 le_rfl).aemeasurable.congr hEq'.symm
    let gLim : Ω → ℝ := fun ω => limUnder atTop (g · ω)
    have hgLim : Measurable[equatorGFFRawDistributionSigma X] gLim := by
      let : MeasurableSpace Ω := equatorGFFRawDistributionSigma X
      exact (StronglyMeasurable.limUnder
        (fun n => (hgmeas n).stronglyMeasurable)).measurable
    have hAEproxy : ∀ᵐ ω ∂P, ∀ n,
        (∫ z, gmcLowerBoxApprox i n z ∂ν ω) = g n ω := by
      apply ae_all_iff.mpr
      intro n
      filter_upwards [hgae n] with ω hω
      rw [hIntEq]
      exact hω
    have hEq : (fun ω => (ν ω B).toReal) =ᵐ[P] gLim := by
      filter_upwards [hAEproxy] with ω hω
      have hfin := hWfinite _ (hM.1 ω)
      have hT : Tendsto (g · ω) atTop (𝓝 (ν ω B).toReal) := by
        have h := @gmcLowerBoxApprox_integral_tendsto i (ν ω) hfin
        exact Tendsto.congr' (Filter.Eventually.of_forall hω) h
      exact hT.limUnder_eq.symm
    exact tendstoInMeasure_of_tendsto_ae
      (fun n => (hFmeas n).aestronglyMeasurable) (by
        apply ae_of_all
        intro ω
        have hfin : IsFiniteMeasure (ν ω) := hWfinite _ (hM.1 ω)
        simpa [Measure.real] using @gmcLowerBoxApprox_integral_tendsto i (ν ω) hfin)
  obtain ⟨Yc, hYc, hYlim⟩ := hM.2
  have hConvTest (f : BoundedContinuousFunction ℂ ℝ) :
      TendstoInMeasure P
        (fun r ω => ∫ z, f z ∂νr r ω) atTop
        (fun ω => ∫ z, f z ∂ν ω) := by
    have hcut (r : ℝ) :
        (fun ω => νr r ω) =ᵐ[P]
          fun ω => (regularizedGMC P Yc γ r ω).withDensity W := by
      filter_upwards [regularizedGMC_ae_eq_of_circleAverage
        P X hX Xc Yc hXc hYc γ r] with ω hω
      simp [νr, μr, hω]
    have hseqEq (r : ℝ) :
        (fun ω => ∫ z, f z ∂νr r ω) =ᵐ[P]
          fun ω => ∫ z, (w * f) z ∂regularizedGMC P Yc γ r ω := by
      filter_upwards [hcut r] with ω hω
      rw [hω, hIntEq]
    have hlimEq : (fun ω => ∫ z, f z ∂ν ω) =ᵐ[P]
        fun ω => ∫ z, (w * f) z ∂M ω := by
      exact ae_of_all P (fun ω => hIntEq _ f)
    exact TendstoInMeasure.congr (fun r => (hseqEq r).symm)
      hlimEq.symm (hYlim _)
  have hεevent (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun r => P {ω | ε ≤ |(νr r ω B).toReal - (ν ω B).toReal|})
        atTop (𝓝 0) := by
    let ε₃ := ε / 3
    have hε₃ : 0 < ε₃ := by positivity
    let den := ENNReal.ofReal ε₃
    have hden0 := (ENNReal.ofReal_pos.mpr hε₃).ne'
    have hdenTop : den ≠ ∞ := ENNReal.ofReal_ne_top
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    let η := min δ 1
    have hηpos : 0 < η := by exact lt_min hδ one_pos
    let large := η / 2
    let small := large / 2
    have hlargepos : 0 < large := by
      exact ENNReal.div_pos hηpos.ne' (by norm_num)
    have hsmallpos : 0 < small := by
      exact ENNReal.div_pos hlargepos.ne' (by norm_num)
    have hhalf (a : ℝ≥0∞) : a / 2 + a / 2 = a := by
      simpa using ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)
    have hRefEventual :=
      ENNReal.tendsto_nhds_zero.mp
        (gmcWeightedLowerBoxRamp_referenceGap_tendsto i w hw)
        (small * den) (by positivity)
    have hBaseEventTendsto :=
      (tendstoInMeasure_iff_norm.mp hBaseTest) ε₃ hε₃
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hRefEventual.and (ENNReal.tendsto_nhds_zero.mp hBaseEventTendsto small hsmallpos))
    let n := N
    have hnRef := (hN N le_rfl).1
    have hnBase := (hN N le_rfl).2
    have hcutError : ∀ r : ℝ,
        P {ω | ε₃ ≤ ‖(νr r ω B).toReal -
          ∫ z, gmcLowerBoxApprox i n z ∂νr r ω‖} ≤ small := by
      intro r
      simpa [den, Real.norm_eq_abs] using (regularizedGMC_weightedLowerBoxApprox_error_le_reference
        P X hX Xc hXc γ r i n w ε₃ hε₃).trans ((ENNReal.div_le_iff hden0 hdenTop).2 hnRef)
    have hmidEventual :=
      ENNReal.tendsto_nhds_zero.mp ((tendstoInMeasure_iff_norm.mp (hConvTest (gmcLowerBoxApprox i n))) ε₃ hε₃) large hlargepos
    have htri (r : ℝ) :
        {ω | ε ≤ ‖(νr r ω B).toReal - (ν ω B).toReal‖} ⊆
        {ω | ε₃ ≤ ‖(νr r ω B).toReal -
          ∫ z, gmcLowerBoxApprox i n z ∂νr r ω‖} ∪
        ({ω | ε₃ ≤ ‖(∫ z, gmcLowerBoxApprox i n z ∂νr r ω) -
          (∫ z, gmcLowerBoxApprox i n z ∂ν ω)‖} ∪
         {ω | ε₃ ≤ ‖(∫ z, gmcLowerBoxApprox i n z ∂ν ω) - (ν ω B).toReal‖}) := by
      intro ω hω
      by_contra hnot
      have h₁ : ¬ ε₃ ≤ ‖(νr r ω B).toReal -
          ∫ z, gmcLowerBoxApprox i n z ∂νr r ω‖ := by
        intro h
        exact hnot (Or.inl h)
      have h₂ : ¬ ε₃ ≤ ‖(∫ z, gmcLowerBoxApprox i n z ∂νr r ω) -
          (∫ z, gmcLowerBoxApprox i n z ∂ν ω)‖ := by
        intro h
        exact hnot (Or.inr (Or.inl h))
      have h₃ : ¬ ε₃ ≤ ‖(∫ z, gmcLowerBoxApprox i n z ∂ν ω) - (ν ω B).toReal‖ := by
        intro h
        exact hnot (Or.inr (Or.inr h))
      have htri₁ := abs_sub_le ((νr r ω B).toReal)
        (∫ z, gmcLowerBoxApprox i n z ∂νr r ω) ((ν ω B).toReal)
      have htri₂ := abs_sub_le
        (∫ z, gmcLowerBoxApprox i n z ∂νr r ω)
        (∫ z, gmcLowerBoxApprox i n z ∂ν ω) ((ν ω B).toReal)
      have hsmall₁ := lt_of_not_ge h₁
      have hsmall₂ := lt_of_not_ge h₂
      have hsmall₃ := lt_of_not_ge h₃
      dsimp [ε₃] at hsmall₁ hsmall₂ hsmall₃
      have hsplit : ε₃ + (ε₃ + ε₃) = ε := by ring
      have hfinal : ‖(νr r ω B).toReal - (ν ω B).toReal‖ < ε := by
        exact lt_of_le_of_lt (htri₁.trans (add_le_add_right htri₂ _)) (by linarith)
      change ε ≤ _ at hω
      exact (not_lt_of_ge hω) hfinal
    filter_upwards [hmidEventual] with r hr
    have hMeasure :
        P {ω | ε ≤ ‖(νr r ω B).toReal - (ν ω B).toReal‖} ≤ small + (large + small) := by
      refine le_trans (measure_mono (htri r)) ?_
      exact le_trans ((measure_union_le _ _).trans
        (add_le_add_right (measure_union_le _ _) _)) (add_le_add (hcutError r) (add_le_add hr hnBase))
    trans η
    · refine le_of_le_of_eq hMeasure ?_
      calc
        small + (large + small) = (small + small) + large := by ac_rfl
        _ = large + large := by rw [show small + small = large by
                                  exact hhalf _]
        _ = η := by
          exact hhalf η
    bound
  rwa [tendstoInMeasure_iff_norm]

end

/-! Comparison of cutoff chaos masses for uniformly convergent spatial weights. -/

private theorem regularizedGMC_withDensity_box_mass_eq_indicator_integral
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω)
    (Xc : Ω → ℂ → ℝ → ℝ)
    (γ r : ℝ) (i : ℚ × ℚ) (w : BoundedContinuousFunction ℂ ℝ)
    (hw : ∀ z, 0 ≤ w z) (ω : Ω)
    (hfin : IsFiniteMeasure (regularizedGMC P Xc γ r ω)) :
    (((regularizedGMC P Xc γ r ω).withDensity
      (fun z => ENNReal.ofReal (w z))) (gmcLowerBox i)).toReal =
      ∫ z, (gmcLowerBox i).indicator w z ∂regularizedGMC P Xc γ r ω := by
  let μ := regularizedGMC P Xc γ r ω
  let W : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (w z)
  have hW : Measurable W := ENNReal.measurable_ofReal.comp w.continuous.measurable
  have hWlt : ∀ᵐ z ∂μ, W z < ∞ := ae_of_all _ (fun z => ENNReal.ofReal_lt_top)
  have hWbound : ∀ z, W z ≤ ENNReal.ofReal ‖w‖ := by
    intro z
    apply ENNReal.ofReal_le_ofReal
    trans |w z|
    · exact le_abs_self _
    exact le_of_eq_of_le (Real.norm_eq_abs _).symm (w.norm_coe_le_norm z)
  have hWint : ∫⁻ z, W z ∂μ ≠ ∞ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (lintegral_mono hWbound) ?_
    rw [lintegral_const]
    finiteness
  have hs : MeasurableSet (gmcLowerBox i) := gmcLowerBox_measurableSet i
  have hIb : ∫ z, (gmcLowerBox i).indicator (fun _ => (1 : ℝ)) z
      ∂μ.withDensity W = ((μ.withDensity W) (gmcLowerBox i)).toReal := by
    exact integral_indicator_one hs
  refine Eq.trans hIb.symm ?_
  rw [integral_withDensity_eq_integral_toReal_smul hW hWlt
    ((gmcLowerBox i).indicator (fun _ : ℂ => (1 : ℝ)))]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ gmcLowerBox i
  · simp [W, Set.indicator, hz, ENNReal.toReal_ofReal (hw z), smul_eq_mul]
  · simp [Set.indicator, hz]

private theorem regularizedGMC_varyingWeight_gap_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ)
    (u v : BoundedContinuousFunction ℂ ℝ) :
    Measurable (fun ω => ∫⁻ z,
      ENNReal.ofReal |u z - v z| ∂regularizedGMC P Xc γ r ω) := by
  have hXμ :=
    regularizedGMC_measurable P X hX Xc hXc γ r
  fun_prop

/-- The cutoff box masses from uniformly convergent nonnegative weights become close in
probability. The estimate is the exact cutoff-intensity bound for the integral of the absolute
weight difference. -/
theorem regularizedGMC_varyingWithDensity_box_mass_diff_tendstoInMeasure
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ : ℝ)
    (u : ℝ → BoundedContinuousFunction ℂ ℝ) (hu : ∀ r z, 0 ≤ u r z)
    (v : BoundedContinuousFunction ℂ ℝ) (hv : ∀ z, 0 ≤ v z)
    (hconv : TendstoUniformly (fun r z => u r z) v atTop) (i : ℚ × ℚ) :
    TendstoInMeasure P
      (fun r ω =>
        (((regularizedGMC P Xc γ r ω).withDensity
          (fun z => ENNReal.ofReal (u r z))) (gmcLowerBox i)).toReal -
        (((regularizedGMC P Xc γ r ω).withDensity
          (fun z => ENNReal.ofReal (v z))) (gmcLowerBox i)).toReal)
      atTop (fun _ => 0) := by
  let B := gmcLowerBox i
  let μ : ℝ → Ω → Measure ℂ := fun r ω => regularizedGMC P Xc γ r ω
  let diff : ℝ → ℂ → ℝ := fun r z => |u r z - v z|
  let gap : ℝ → Ω → ℝ≥0∞ := fun r ω => ∫⁻ z,
    ENNReal.ofReal (diff r z) ∂μ r ω
  let refMass : ℝ≥0∞ := gmcReferenceMeasure Set.univ
  have hμMeas (r : ℝ) := regularizedGMC_measurable P X hX Xc hXc γ r
  have hgapMeas (r : ℝ) : Measurable (gap r) := by
    fun_prop
  have hdiffBound (r : ℝ) (z : ℂ) : diff r z ≤ ‖u r - v‖ := by
    exact le_of_eq_of_le (Real.norm_eq_abs _).symm ((u r - v).norm_coe_le_norm z)
  have hnorm : Tendsto (‖u · - v‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have huni := (Metric.tendstoUniformly_iff.mp hconv) (ε / 2) (by linarith)
    filter_upwards [huni] with r hr
    have hle : ‖u r - v‖ ≤ ε / 2 := by
      apply (BoundedContinuousFunction.norm_le (by linarith)).2
      intro z
      have hz := hr z
      rw [Real.norm_eq_abs]
      have hz' : |u r z - v z| < ε / 2 := by
        simpa [Real.dist_eq, abs_sub_comm] using hz
      exact le_of_lt hz'
    have hstrict : ε / 2 < ε := by linarith
    have hle' : ‖u r - v‖ < ε := lt_of_le_of_lt hle hstrict
    simpa [Real.dist_eq, abs_of_nonneg] using hle'
  have hgapExpectation (r : ℝ) :
      ∫⁻ ω, gap r ω ∂P = ∫⁻ z, ENNReal.ofReal (diff r z) ∂gmcReferenceMeasure := by
    exact regularizedGMC_lintegral_test_eq_reference P X hX Xc hXc γ r
      _
      (ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp
          ((u r).continuous.measurable.sub v.continuous.measurable)))
  have hgapBound (r : ℝ) :
      ∫⁻ z, ENNReal.ofReal (diff r z) ∂gmcReferenceMeasure ≤
        ENNReal.ofReal ‖u r - v‖ * refMass := by
    rw [← lintegral_const]
    apply lintegral_mono
    intro z
    bound
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  let den : ℝ≥0∞ := ENNReal.ofReal ε
  have hden0 : den ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have hdenTop : den ≠ ∞ := ENNReal.ofReal_ne_top
  have hrefTop : refMass ≠ ∞ := by
    exact gmcReferenceMeasure_univ_ne_top
  have hprobT : Tendsto (fun r =>
      (ENNReal.ofReal ‖u r - v‖ * refMass) / den) atTop (𝓝 0) := by
    have hmul' := ((ENNReal.continuous_mul_const hrefTop).tendsto
      (ENNReal.ofReal 0)).comp ((ENNReal.continuous_ofReal.tendsto 0).comp hnorm)
    change Tendsto (ENNReal.ofReal ‖u · - v‖ * refMass) atTop
      (𝓝 (ENNReal.ofReal 0 * refMass)) at hmul'
    have hmul : Tendsto (ENNReal.ofReal ‖u · - v‖ * refMass)
        atTop (𝓝 0) := by simpa using hmul'
    have hdiv' := ((ENNReal.continuous_div_const den hden0).tendsto 0).comp hmul
    change Tendsto (ENNReal.ofReal ‖u · - v‖ * refMass / den) atTop
      (𝓝 (0 / den)) at hdiv'
    simpa [zero_div] using hdiv'
  have hεevent : ∀ r : ℝ,
      P {ω | ε ≤ |(((μ r ω).withDensity
        (fun z => ENNReal.ofReal (u r z))) B).toReal -
        (((μ r ω).withDensity (fun z => ENNReal.ofReal (v z))) B).toReal|} ≤
        (ENNReal.ofReal ‖u r - v‖ * refMass) / den := by
    intro r
    have hfinite : ∀ᵐ ω ∂P, IsFiniteMeasure (μ r ω) := by
      have hmass : ∫⁻ ω, (μ r ω) Set.univ ∂P = gmcReferenceMeasure Set.univ := by
        simpa using regularizedGMC_lintegral_test_eq_reference P X hX Xc hXc γ r
          (fun _ => 1) measurable_const
      have hm : Measurable (fun ω => (μ r ω) Set.univ) :=
        (Measure.measurable_coe MeasurableSet.univ).comp (hμMeas r)
      have href : gmcReferenceMeasure Set.univ ≠ ∞ := gmcReferenceMeasure_univ_ne_top
      filter_upwards [ae_lt_top hm (by exact hmass ▸ href)] with ω hω
      exact ⟨hω⟩
    have hsub : ∀ᵐ ω ∂P,
        ε ≤ |(((μ r ω).withDensity (fun z => ENNReal.ofReal (u r z))) B).toReal -
            (((μ r ω).withDensity (fun z => ENNReal.ofReal (v z))) B).toReal| →
          ENNReal.ofReal ε ≤ gap r ω := by
      filter_upwards [hfinite] with ω hμfin hω
      have hmassU := regularizedGMC_withDensity_box_mass_eq_indicator_integral
        P Xc γ r i (u r) (hu r) ω hμfin
      have hmassV := regularizedGMC_withDensity_box_mass_eq_indicator_integral
        P Xc γ r i v hv ω hμfin
      let fU := B.indicator (u r)
      let fV := B.indicator v
      have hmemU :=
        @MemLp.of_bound ℂ ℝ _ 1 (μ r ω) _ hμfin fU ((u r).continuous.measurable.indicator
          (gmcLowerBox_measurableSet i)).aestronglyMeasurable
          ‖u r‖ (by
            filter_upwards [] with z
            by_cases hz : z ∈ B
            · simpa [fU, hz, Real.norm_eq_abs] using (u r).norm_coe_le_norm z
            · simp [fU, hz])
      have hmemV :=
        @MemLp.of_bound ℂ ℝ _ 1 (μ r ω) _ hμfin fV (v.continuous.measurable.indicator
          (gmcLowerBox_measurableSet i)).aestronglyMeasurable
          ‖v‖ (by
            filter_upwards [] with z
            by_cases hz : z ∈ B
            · simpa [fV, hz, Real.norm_eq_abs] using v.norm_coe_le_norm z
            · simp [fV, hz])
      have hdist := dist_integral_le_lintegral_edist
        (hmemU.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 1))
        (hmemV.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 1))
      conv at hω => rhs; rhs; equals ∫ z, fU z ∂μ r ω - ∫ z, fV z ∂μ r ω => rw [hmassU, hmassV]
      have hgap : ∫⁻ z, edist (fU z) (fV z) ∂μ r ω ≤ gap r ω := by
        apply lintegral_mono
        intro z
        by_cases hz : z ∈ B
        · simp [fU, fV, hz, edist_dist, Real.dist_eq, diff]
        · simp [fU, fV, hz]
      have hgapTop : gap r ω ≠ ∞ := by
        apply ne_of_lt
        refine lt_of_le_of_lt (b := ∫⁻ z, ENNReal.ofReal ‖u r - v‖ ∂μ r ω) ?_ ?_
        · apply lintegral_mono
          intro z
          bound
        rw [lintegral_const]
        finiteness
      have hdist2 : dist (∫ z, fU z ∂μ r ω) (∫ z, fV z ∂μ r ω) ≤
          (gap r ω).toReal := by
        exact le_trans hdist (ENNReal.toReal_mono hgapTop hgap)
      have hεgap := hω.trans hdist2
      exact (ENNReal.ofReal_le_iff_le_toReal hgapTop).2 hεgap
    have hmarkov : P {ω | ENNReal.ofReal ε ≤ gap r ω} ≤
        (∫⁻ ω, gap r ω ∂P) / den := by
      apply meas_ge_le_lintegral_div (hgapMeas r).aemeasurable
      · exact hden0
      · exact hdenTop
    refine le_trans (measure_mono_ae hsub) ?_
    refine le_trans hmarkov ?_
    rw [hgapExpectation]
    exact ENNReal.div_le_div_right (hgapBound r) den
  have hprob : Tendsto (fun r => P {ω | ε ≤ |(
      (((μ r ω).withDensity (fun z => ENNReal.ofReal (u r z))) B).toReal -
      (((μ r ω).withDensity (fun z => ENNReal.ofReal (v z))) B).toReal)|})
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hprobT
    · exact Filter.Eventually.of_forall (fun r => bot_le)
    · exact Filter.Eventually.of_forall hεevent
  simpa using hprob

/-! Convergence of weighted cutoff total masses. -/

private theorem weightedTotal_eq_integral
    (μ : Measure ℂ) (hμ : IsFiniteMeasure μ)
    (w : BoundedContinuousFunction ℂ ℝ) (hw : ∀ z, 0 ≤ w z) :
    ((μ.withDensity (fun z => ENNReal.ofReal (w z))) Set.univ).toReal =
      ∫ z, w z ∂μ := by
  let W : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (w z)
  have hW : Measurable W := ENNReal.measurable_ofReal.comp w.continuous.measurable
  have hWbound : ∀ z, W z ≤ ENNReal.ofReal ‖w‖ := by
    intro z
    apply ENNReal.ofReal_le_ofReal
    refine le_of_eq_of_le (abs_of_nonneg (hw z)).symm ?_
    exact le_of_eq_of_le (Real.norm_eq_abs _).symm (w.norm_coe_le_norm z)
  have hWint : ∫⁻ z, W z ∂μ ≠ ∞ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (lintegral_mono hWbound) ?_
    rw [lintegral_const]
    finiteness
  have hWfinite : IsFiniteMeasure (μ.withDensity W) := isFiniteMeasure_withDensity hWint
  have hconst : ∫ z, (1 : BoundedContinuousFunction ℂ ℝ) z ∂μ.withDensity W =
      ((μ.withDensity W) Set.univ).toReal := by
    let _ : IsFiniteMeasure (μ.withDensity W) := hWfinite
    rw [← Measure.real_def]
    simp [integral_const]
  have hInt := integral_withDensity_eq_integral_toReal_smul hW hWlt (1 : BoundedContinuousFunction ℂ ℝ)
  apply Eq.trans hconst.symm
  rw [hInt]
  apply integral_congr_ae
  filter_upwards [] with z
  simp [W, ENNReal.toReal_ofReal (hw z), smul_eq_mul]
where
  hWlt : ∀ᵐ z ∂μ, ENNReal.ofReal (w z) < ∞ := ae_of_all _ (fun z => ENNReal.ofReal_lt_top)

/-- A fixed nonnegative bounded-continuous weight gives convergence of the weighted total
cutoff mass for every `IsGMCOf` limit. -/
theorem regularizedGMC_withDensity_univ_mass_tendstoInMeasure
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ : ℝ)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (w : BoundedContinuousFunction ℂ ℝ) (hw : ∀ z, 0 ≤ w z) :
    TendstoInMeasure P
      (fun r ω => (((regularizedGMC P Xc γ r ω).withDensity
        (fun z => ENNReal.ofReal (w z))) Set.univ).toReal) atTop
      (fun ω => ((M ω).withDensity
        (fun z => ENNReal.ofReal (w z)) Set.univ).toReal) := by
  obtain ⟨Yc, hYc, hYlim⟩ := hM.2
  have hTest : TendstoInMeasure P
      (fun r ω => ∫ z, w z ∂regularizedGMC P Xc γ r ω) atTop
      (fun ω => ∫ z, w z ∂M ω) := by
    have hcut (r : ℝ) :
        (fun ω => ∫ z, w z ∂regularizedGMC P Xc γ r ω) =ᵐ[P]
          fun ω => ∫ z, w z ∂regularizedGMC P Yc γ r ω := by
      filter_upwards [regularizedGMC_ae_eq_of_circleAverage P X hX Xc Yc hXc hYc γ r]
        with ω hω
      rw [hω]
    exact TendstoInMeasure.congr (fun r => (hcut r).symm)
      (Filter.Eventually.of_forall fun _ => rfl) (hYlim w)
  have hleft (r : ℝ) :
      (fun ω => (((regularizedGMC P Xc γ r ω).withDensity
        (fun z => ENNReal.ofReal (w z))) Set.univ).toReal) =ᵐ[P]
        fun ω => ∫ z, w z ∂regularizedGMC P Xc γ r ω := by
    filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ r] with ω hω
    exact weightedTotal_eq_integral _ hω w hw
  have hright :
      (fun ω => ((M ω).withDensity (fun z => ENNReal.ofReal (w z)) Set.univ).toReal) =ᵐ[P]
        fun ω => ∫ z, w z ∂M ω := by
    exact ae_of_all P (fun ω => weightedTotal_eq_integral _ (hM.1 ω) w hw)
  exact TendstoInMeasure.congr (fun r => (hleft r).symm) hright.symm hTest

/-! Uniformly varying weights give close cutoff total masses. -/

private theorem weightedTotal_eq_integral_local
    (μ : Measure ℂ) (hμ : IsFiniteMeasure μ)
    (w : BoundedContinuousFunction ℂ ℝ) (hw : ∀ z, 0 ≤ w z) :
    ((μ.withDensity (fun z => ENNReal.ofReal (w z))) Set.univ).toReal =
      ∫ z, w z ∂μ := by
  let W : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (w z)
  have hW : Measurable W := ENNReal.measurable_ofReal.comp w.continuous.measurable
  have hWint : ∫⁻ z, W z ∂μ ≠ ∞ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (lintegral_mono (by
      intro z
      apply ENNReal.ofReal_le_ofReal
      calc
        w z = |w z| := (abs_of_nonneg (hw z)).symm
        _ = ‖w z‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖w‖ := w.norm_coe_le_norm z)) ?_
    rw [lintegral_const]
    finiteness
  have hWfinite : IsFiniteMeasure (μ.withDensity W) := isFiniteMeasure_withDensity hWint
  have hconst : ∫ z, (1 : BoundedContinuousFunction ℂ ℝ) z ∂μ.withDensity W =
      ((μ.withDensity W) Set.univ).toReal := by
    let _ : IsFiniteMeasure (μ.withDensity W) := hWfinite
    rw [← Measure.real_def]
    simp [integral_const]
  have hWlt : ∀ᵐ z ∂μ, W z < ∞ := ae_of_all _ (fun z => ENNReal.ofReal_lt_top)
  have hInt := integral_withDensity_eq_integral_toReal_smul hW hWlt
    (1 : BoundedContinuousFunction ℂ ℝ)
  refine Eq.trans hconst.symm ?_
  rw [hInt]
  apply integral_congr_ae
  filter_upwards [] with z
  simp [W, ENNReal.toReal_ofReal (hw z), smul_eq_mul]

/-- The total masses obtained from a uniformly convergent family of nonnegative BCF weights
become close in probability at the same GMC cutoff. -/
theorem regularizedGMC_varyingWithDensity_univ_mass_diff_tendstoInMeasure
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ : ℝ)
    (u : ℝ → BoundedContinuousFunction ℂ ℝ) (hu : ∀ r z, 0 ≤ u r z)
    (v : BoundedContinuousFunction ℂ ℝ) (hv : ∀ z, 0 ≤ v z)
    (hconv : TendstoUniformly (fun r z => u r z) v atTop) :
    TendstoInMeasure P
      (fun r ω =>
        (((regularizedGMC P Xc γ r ω).withDensity
          (fun z => ENNReal.ofReal (u r z))) Set.univ).toReal -
        (((regularizedGMC P Xc γ r ω).withDensity
          (fun z => ENNReal.ofReal (v z))) Set.univ).toReal)
      atTop (fun _ => 0) := by
  let μ : ℝ → Ω → Measure ℂ := fun r ω => regularizedGMC P Xc γ r ω
  let diff : ℝ → ℂ → ℝ := fun r z => |u r z - v z|
  let gap : ℝ → Ω → ℝ≥0∞ := fun r ω =>
    ∫⁻ z, ENNReal.ofReal (diff r z) ∂μ r ω
  let refMass : ℝ≥0∞ := gmcReferenceMeasure Set.univ
  have hμMeas (r : ℝ) : Measurable (μ r) :=
    regularizedGMC_measurable P X hX Xc hXc γ r
  have hdiffMeas (r : ℝ) : Measurable (fun z => ENNReal.ofReal (diff r z)) := by
    fun_prop
  have hgapMeas (r : ℝ) :=
    (Measure.measurable_lintegral (hdiffMeas r)).comp (hμMeas r)
  have hdiffBound (r : ℝ) (z : ℂ) := le_of_eq_of_le (Real.norm_eq_abs _).symm ((u r - v).norm_coe_le_norm z)
  have hnorm : Tendsto (‖u · - v‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [((Metric.tendstoUniformly_iff.mp hconv) (ε / 2) (by linarith))] with r hr
    have hle : ‖u r - v‖ ≤ ε / 2 := by
      apply (BoundedContinuousFunction.norm_le (by linarith)).2
      intro z
      have hz := hr z
      rw [Real.norm_eq_abs]
      apply le_of_lt
      simpa [Real.dist_eq, abs_sub_comm] using hz
    have hstrict : ε / 2 < ε := by linarith
    simpa [Real.dist_eq, abs_of_nonneg] using lt_of_le_of_lt hle hstrict
  have hgapExpectation (r : ℝ) := regularizedGMC_lintegral_test_eq_reference P X hX Xc hXc γ r
      _ (hdiffMeas r)
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  let den : ℝ≥0∞ := ENNReal.ofReal ε
  have hden0 : den ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have hdenTop : den ≠ ∞ := ENNReal.ofReal_ne_top
  have hrefTop := DOZZ.Proofs.gmcReferenceMeasure_univ_ne_top
  have hprobT : Tendsto (fun r =>
      (ENNReal.ofReal ‖u r - v‖ * refMass) / den) atTop (𝓝 0) := by
    have hmul' := ((ENNReal.continuous_mul_const hrefTop).tendsto
      (ENNReal.ofReal 0)).comp ((ENNReal.continuous_ofReal.tendsto 0).comp hnorm)
    change Tendsto (ENNReal.ofReal ‖u · - v‖ * refMass) atTop
      (𝓝 (ENNReal.ofReal 0 * refMass)) at hmul'
    have hmul : Tendsto (ENNReal.ofReal ‖u · - v‖ * refMass)
        atTop (𝓝 0) := by simpa using hmul'
    have hdiv := (ENNReal.continuous_div_const den hden0).tendsto 0
    have hdiv' := hdiv.comp hmul
    change Tendsto (ENNReal.ofReal ‖u · - v‖ * refMass / den) atTop
      (𝓝 (0 / den)) at hdiv'
    simpa [zero_div] using hdiv'
  have hεevent (r : ℝ) : P {ω | ε ≤ |(
      (((μ r ω).withDensity (fun z => ENNReal.ofReal (u r z))) Set.univ).toReal -
      (((μ r ω).withDensity (fun z => ENNReal.ofReal (v z))) Set.univ).toReal)|} ≤
      (ENNReal.ofReal ‖u r - v‖ * refMass) / den := by
    have hfinite : ∀ᵐ ω ∂P, IsFiniteMeasure (μ r ω) := by
      have hmass : ∫⁻ ω, (μ r ω) Set.univ ∂P = gmcReferenceMeasure Set.univ := by
        simpa using regularizedGMC_lintegral_test_eq_reference P X hX Xc hXc γ r
          (fun _ => 1) measurable_const
      have htotalMeas : Measurable (fun ω => (μ r ω) Set.univ) :=
        (Measure.measurable_coe MeasurableSet.univ).comp (hμMeas r)
      have href : gmcReferenceMeasure Set.univ ≠ ∞ := gmcReferenceMeasure_univ_ne_top
      filter_upwards [ae_lt_top htotalMeas (by exact hmass ▸ href)] with ω hω
      exact ⟨hω⟩
    have hsub : ∀ᵐ ω ∂P,
        ε ≤ |(((μ r ω).withDensity (fun z => ENNReal.ofReal (u r z))) Set.univ).toReal -
            (((μ r ω).withDensity (fun z => ENNReal.ofReal (v z))) Set.univ).toReal| →
          ENNReal.ofReal ε ≤ gap r ω := by
      filter_upwards [hfinite] with ω hμfin hω
      have hdist := dist_integral_le_lintegral_edist
        ((@MemLp.of_bound ℂ ℝ _ 1 (μ r ω) _ hμfin (u r)
          (u r).continuous.measurable.aestronglyMeasurable ‖u r‖
          (ae_of_all _ (u r).norm_coe_le_norm)).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 1))
        ((@MemLp.of_bound ℂ ℝ _ 1 (μ r ω) _ hμfin v
          v.continuous.measurable.aestronglyMeasurable ‖v‖
          (ae_of_all _ v.norm_coe_le_norm)).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 1))
      conv at hω => rhs; rhs; rw [weightedTotal_eq_integral_local _ hμfin _ (hu r), weightedTotal_eq_integral_local _ hμfin v hv]
      have hdist2 : dist (∫ z, u r z ∂μ r ω) (∫ z, v z ∂μ r ω) ≤
          (gap r ω).toReal := by
        refine le_of_le_of_eq hdist ?_
        congr 1
        apply lintegral_congr
        intro z
        simp [diff, edist_dist, Real.dist_eq]
      have hεgap := hω.trans hdist2
      refine (ENNReal.ofReal_le_iff_le_toReal ?_).2 hεgap
      apply ne_of_lt
      refine lt_of_le_of_lt (b := ∫⁻ z, ENNReal.ofReal ‖u r - v‖ ∂μ r ω) ?_ ?_
      · apply lintegral_mono
        intro z
        bound
      rw [lintegral_const]
      finiteness
    have hmarkov : P {ω | ENNReal.ofReal ε ≤ gap r ω} ≤
        (∫⁻ ω, gap r ω ∂P) / den := by
      apply meas_ge_le_lintegral_div (hgapMeas r).aemeasurable
      · exact hden0
      · exact hdenTop
    refine le_trans (measure_mono_ae hsub) ?_
    refine le_trans hmarkov ?_
    rw [hgapExpectation]
    exact ENNReal.div_le_div_right (by
      rw [← lintegral_const]
      apply lintegral_mono
      intro z
      bound) den
  have hprob : Tendsto (fun r => P {ω | ε ≤ |(
      (((μ r ω).withDensity (fun z => ENNReal.ofReal (u r z))) Set.univ).toReal -
      (((μ r ω).withDensity (fun z => ENNReal.ofReal (v z))) Set.univ).toReal)|})
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hprobT
    · exact Filter.Eventually.of_forall (fun r => bot_le)
    · exact Filter.Eventually.of_forall hεevent
  simpa using hprob

end DOZZ.Proofs
