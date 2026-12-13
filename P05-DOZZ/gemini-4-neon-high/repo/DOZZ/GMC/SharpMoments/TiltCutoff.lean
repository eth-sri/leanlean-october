/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Construction.GMCGeneralTiltLimit
public import DOZZ.GMC.Construction.GMCGeneralTiltRawCutoff
public import DOZZ.GMC.Construction.GMCUniqueAe

/-! # Cameron–Martin tilt for the field, one cutoff chaos and the limit chaos -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Distributions ENNReal NNReal BoundedContinuousFunction

namespace DOZZ.Proofs

/-- Cameron–Martin for joint functionals of the test coordinates, one cutoff chaos and the limit
chaos: tilting by `L` multiplies the cutoff chaos by `exp (γ Cov(X_r(x), L))` and the limit chaos
by `exp (γ c)`. With `L = γ X_r(u)` and Tonelli this gives finite-cutoff rooting. -/
theorem equatorGFF_GMC_tilt_cutoff
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (L : Ω → ℝ) (hL : IsGaussianL2Limit P X L) (c : BoundedContinuousFunction ℂ ℝ)
    (hc : TendstoUniformly
      (fun (r : ℝ) (x : ℂ) => gaussianCovariance P (fun ω => Xc ω x r) L) c atTop)
    (r : ℝ) (H : (TestFn → ℝ) → Measure ℂ → Measure ℂ → ℝ≥0∞)
    (hH : Measurable (fun q : (TestFn → ℝ) × Measure ℂ × Measure ℂ => H q.1 q.2.1 q.2.2)) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (L ω - gaussianVariance P L / 2)) *
        H (fun f => X ω f) (regularizedGMC P Xc γ r ω) (M ω) ∂P) =
      ∫⁻ ω, H (fun f => X ω f + gaussianCovariance P (fun ω => X ω f) L)
        ((regularizedGMC P Xc γ r ω).withDensity (fun x => ENNReal.ofReal (Real.exp
          (γ * gaussianCovariance P (fun ω => Xc ω x r) L))))
        ((M ω).withDensity (fun x => ENNReal.ofReal (Real.exp (γ * c x)))) ∂P := by
  classical
  let _ : IsProbabilityMeasure P := hX.1
  let boxEval : Measure ℂ → Option (ℚ × ℚ) → ℝ≥0∞ := fun μ j => μ (gmcTiltCoordinateSet j)
  have hboxM : Measurable boxEval := measurable_pi_iff.2 fun j =>
    Measure.measurable_coe (match j with | none => MeasurableSet.univ | some i => gmcLowerBox_measurableSet i)
  have hboxEq (μ : FiniteMeasure ℂ) : boxEval (μ : Measure ℂ) = gmcFiniteMeasureEval μ :=
    funext fun j => by cases j <;> rfl
  have hfactor : ∀ {α : Type*} [MeasurableSpace α] (F : α → Measure ℂ → ℝ≥0∞),
      Measurable (fun p : α × Measure ℂ => F p.1 p.2) →
      ∃ G : α × (Option (ℚ × ℚ) → ℝ≥0∞) → ℝ≥0∞, Measurable G ∧
        ∀ (a : α) (μ : FiniteMeasure ℂ), F a (μ : Measure ℂ) = G (a, gmcFiniteMeasureEval μ) := by
    intro α mA F hF
    let j : α × FiniteMeasure ℂ → α × (Option (ℚ × ℚ) → ℝ≥0∞) := fun p => (p.1, gmcFiniteMeasureEval p.2)
    have hSigma : MeasurableSpace.comap j (mA.prod MeasurableSpace.pi) = mA.prod inferInstance := by
      rw [MeasurableSpace.comap_prodMk, MeasurableSpace.prod,
        show (inferInstance : MeasurableSpace (FiniteMeasure ℂ)) =
          MeasurableSpace.comap gmcFiniteMeasureEval MeasurableSpace.pi from gmcFiniteMeasure_sigma_eq,
        MeasurableSpace.comap_comp]; rfl
    have hPull : @Measurable (α × FiniteMeasure ℂ) ℝ≥0∞ (MeasurableSpace.comap j (mA.prod MeasurableSpace.pi)) _
        (fun p => F p.1 (p.2 : Measure ℂ)) := by
      rw [hSigma]; exact hF.comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
    obtain ⟨G, hG, hGf⟩ := hPull.exists_eq_measurable_comp
    exact ⟨G, hG, fun a μ => congrFun hGf (a, μ)⟩
  obtain ⟨G₁, hG₁, hfac₁⟩ := hfactor (fun p : (TestFn → ℝ) × Measure ℂ => fun ν => H p.1 p.2 ν)
    (hH.comp (f := fun q : ((TestFn → ℝ) × Measure ℂ) × Measure ℂ => (q.1.1, q.1.2, q.2)) (by fun_prop))
  obtain ⟨G₂, hG₂, hfac₂⟩ := hfactor (fun p : (TestFn → ℝ) × (Option (ℚ × ℚ) → ℝ≥0∞) => fun μ => G₁ ((p.1, μ), p.2))
    (hG₁.comp (f := fun q : ((TestFn → ℝ) × (Option (ℚ × ℚ) → ℝ≥0∞)) × Measure ℂ => ((q.1.1, q.2), q.1.2)) (by fun_prop))
  let G : (TestFn → ℝ) × (Option (ℚ × ℚ) → ℝ≥0∞) × (Option (ℚ × ℚ) → ℝ≥0∞) → ℝ≥0∞ := fun q => G₂ ((q.1, q.2.2), q.2.1)
  have hG : Measurable G := hG₂.comp (f := fun q : (TestFn → ℝ) × (Option (ℚ × ℚ) → ℝ≥0∞) × (Option (ℚ × ℚ) → ℝ≥0∞) =>
    ((q.1, q.2.2), q.2.1)) (by fun_prop)
  have hGfac (a : TestFn → ℝ) (μ ν : FiniteMeasure ℂ) : H a (μ : Measure ℂ) (ν : Measure ℂ) =
      G (a, gmcFiniteMeasureEval μ, gmcFiniteMeasureEval ν) := by rw [hfac₁ (a, (μ : Measure ℂ)) ν, hfac₂ (a, gmcFiniteMeasureEval ν) μ]
  obtain ⟨Xr, hXr, hRaw⟩ := exists_raw_equatorGFF_circle_average_witness X hX
  obtain ⟨E, hE, hEfac⟩ := (@Measurable.comp Ω (Measure ℂ) (Option (ℚ × ℚ) → ℝ≥0∞)
    (equatorGFFRawDistributionSigma X) _ _ boxEval _ hboxM
    (regularizedGMC_raw_measurable_of_joint P X hX Xr hXr γ r (hRaw r))).exists_eq_measurable_comp
  have hEae : ∀ᵐ ω ∂P, boxEval (regularizedGMC P Xc γ r ω) = E (fun f => X ω f) :=
    (regularizedGMC_ae_eq_of_circleAverage P X hX Xc Xr hXc hXr γ r).mono fun ω hω => hω ▸ congrFun hEfac ω
  have hShift : ∀ᵐ ω ∂P,
      boxEval ((regularizedGMC P Xc γ r ω).withDensity (fun x => ENNReal.ofReal
          (Real.exp (γ * gaussianCovariance P (fun ω' => Xc ω' x r) L)))) =
        E (fun f => X ω f + gaussianCovariance P (fun ω' => X ω' f) L) ∧
      (regularizedGMC P Xc γ r ω).withDensity (fun x => ENNReal.ofReal
          (Real.exp (γ * gaussianCovariance P (fun ω' => Xc ω' x r) L))) Set.univ ≠ ⊤ := by
    let S : Set ((TestFn → ℝ) × Measure ℂ) := {q | boxEval q.2 = E q.1} ∩ {q | q.2 Set.univ ≠ ⊤}
    have hS : MeasurableSet S := (measurableSet_eq_fun (hboxM.comp measurable_snd) (hE.comp measurable_fst)).inter
      ((measurableSet_singleton ⊤).compl.preimage ((Measure.measurable_coe MeasurableSet.univ).comp measurable_snd))
    let H₀ : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞ := fun φ μ => Sᶜ.indicator 1 (φ, μ)
    have hH₀ : Measurable (fun q : (TestFn → ℝ) × Measure ℂ => H₀ q.1 q.2) := measurable_one.indicator hS.compl
    have hT0 := equatorGFF_tilted_test_regularizedGMC_cutoff_lintegral P X hX Xc hXc γ r L hL H₀ hH₀
    have hL0 : (∫⁻ ω, ENNReal.ofReal (Real.exp (L ω - gaussianVariance P L / 2)) *
        H₀ (fun f => X ω f) (regularizedGMC P Xc γ r ω) ∂P) = 0 := by
      rw [lintegral_eq_zero_iff']
      · filter_upwards [hEae, regularizedGMC_finite_ae P X hX Xc hXc γ r] with ω hω hfin
        simp [H₀, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (show (_, _) ∈ S from ⟨hω, measure_ne_top _ _⟩))]
      · exact ((Real.measurable_exp.comp_aemeasurable (hL.1.aestronglyMeasurable.aemeasurable.sub_const _)).ennreal_ofReal).mul
          (hH₀.comp ((measurable_pi_iff.mpr fun f => (hX.2 f).1).prodMk (regularizedGMC_measurable P X hX Xc hXc γ r))).aemeasurable
    rw [hL0] at hT0
    have hw : Measurable (fun x : ℂ => ENNReal.ofReal (Real.exp (γ * gaussianCovariance P (fun ω' => Xc ω' x r) L))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((continuous_gaussianCovariance_circle_of_IsGaussianL2Limit P X hX Xc hXc L hL r).measurable.const_mul γ))
    have hwd : Measurable (fun μ : Measure ℂ => μ.withDensity
        (fun x => ENNReal.ofReal (Real.exp (γ * gaussianCovariance P (fun ω' => Xc ω' x r) L)))) :=
      Measure.measurable_of_measurable_coe _ fun A hA => by
        rw [show (fun μ : Measure ℂ => μ.withDensity _ A) = fun μ => ∫⁻ x, A.indicator _ x ∂μ from
          funext fun μ => by rw [withDensity_apply _ hA, ← lintegral_indicator hA]]
        exact Measure.measurable_lintegral (hw.indicator hA)
    have hRM : Measurable (fun ω => H₀ (fun f => X ω f + gaussianCovariance P (fun ω' => X ω' f) L)
        ((regularizedGMC P Xc γ r ω).withDensity _)) :=
      hH₀.comp ((measurable_pi_iff.mpr fun f => (hX.2 f).1.add_const _).prodMk
        (hwd.comp (regularizedGMC_measurable P X hX Xc hXc γ r)))
    exact ((lintegral_eq_zero_iff hRM).mp hT0.symm).mono fun ω hω => by
      by_contra hnot
      have hone : H₀ _ _ = 1 := by simp [H₀, Set.indicator_of_mem (Set.mem_compl hnot)]
      exact zero_ne_one (hω ▸ hone)
  let H' : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞ := fun φ μ => G (φ, E φ, boxEval μ)
  have hH' : Measurable (fun q : (TestFn → ℝ) × Measure ℂ => H' q.1 q.2) :=
    hG.comp (measurable_fst.prodMk ((hE.comp measurable_fst).prodMk (hboxM.comp measurable_snd)))
  calc _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (L ω - gaussianVariance P L / 2)) * H' (fun f => X ω f) (M ω) ∂P :=
        lintegral_congr_ae <| by
          filter_upwards [hEae, regularizedGMC_finite_ae P X hX Xc hXc γ r] with ω hω hfin
          congr 1; rw [hGfac (fun f => X ω f) ⟨_, hfin⟩ ⟨_, hM.1 ω⟩, ← hboxEq, ← hboxEq, hω]
    _ = ∫⁻ ω, H' (fun f => X ω f + gaussianCovariance P (fun ω => X ω f) L)
          ((M ω).withDensity (fun x => ENNReal.ofReal (Real.exp (γ * c x)))) ∂P :=
        equatorGFF_GMC_tilt P X hX γ hγ hγ2 M hM Xc hXc L hL c hc H' hH'
    _ = _ := lintegral_congr_ae <| hShift.mono fun ω hω => by
        have _ := hM.1 ω
        have hfinM : IsFiniteMeasure ((M ω).withDensity (fun x => ENNReal.ofReal (Real.exp (γ * c x)))) :=
          isFiniteMeasure_withDensity <| ne_of_lt <| lt_of_le_of_lt
            ((lintegral_mono fun x => ENNReal.ofReal_le_ofReal <| Real.exp_le_exp.mpr <|
              (le_abs_self _).trans <| (abs_mul γ (c x)).le.trans <|
                mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.le.trans (c.norm_coe_le_norm x)) (abs_nonneg _)).trans
              (lintegral_const _).le)
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ Set.univ))
        rw [hGfac _ ⟨_, ⟨hω.2.lt_top⟩⟩ ⟨_, hfinM⟩, ← hboxEq, ← hboxEq, hω.1]

end DOZZ.Proofs
