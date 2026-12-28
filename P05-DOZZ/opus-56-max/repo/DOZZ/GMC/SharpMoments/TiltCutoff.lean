module

public import DOZZ.GMC.Construction.GMCGeneralTiltLimit
public import DOZZ.GMC.Construction.GMCGeneralTiltRawCutoff
public import DOZZ.GMC.Moments.InversionKernelLaw
public import DOZZ.GMC.Construction.RootedContinuousCutoff
public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import DOZZ.GMC.Construction.GMCGeneralTiltBasisProxy
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.Statements.Complex.ComplexPolydisc

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Distributions ENNReal NNReal BoundedContinuousFunction

namespace DOZZ.Proofs

/-- Box coordinates of an arbitrary planar measure: total mass and rational lower-box masses. -/
def gmcBoxEval (μ : Measure ℂ) : Option (ℚ × ℚ) → ℝ≥0∞ :=
  fun j => μ (gmcTiltCoordinateSet j)

theorem measurable_gmcBoxEval : Measurable gmcBoxEval := by
  rw [measurable_pi_iff]
  intro j
  exact Measure.measurable_coe (by
      cases j with
      | none => exact MeasurableSet.univ
      | some i => exact gmcLowerBox_measurableSet i)

theorem gmcBoxEval_eq_finiteMeasureEval {μ : FiniteMeasure ℂ} :
    gmcBoxEval μ = gmcFiniteMeasureEval μ := by
  rfl

/-- Weighting a measure by a fixed measurable density is a measurable operation. -/
theorem measurable_measure_withDensity {w : ℂ → ℝ≥0∞} (hw : Measurable w) :
    Measurable  fun μ : Measure ℂ => μ.withDensity w  := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  rw [show (fun μ  => μ.withDensity w A) =
      fun μ => ∫⁻ x, A.indicator w x ∂μ by simp_all]
  fun_prop

/-- A measurable functional of a parameter and a finite measure factors measurably through the
parameter and the box coordinates of the measure. -/
theorem gmc_measurable_factor_finiteEval_param {α : Type*} [MeasurableSpace α]
    (H : α → Measure ℂ → ℝ≥0∞)
    (hH : Measurable  fun p : α × Measure ℂ => H p.1 p.2 ) :
    ∃ G : α × (Option (ℚ × ℚ) → ℝ≥0∞) → ℝ≥0∞, Measurable G ∧
      ∀ a (μ : FiniteMeasure ℂ), H a μ = G (a, gmcFiniteMeasureEval μ) := by
  let mA : MeasurableSpace α := inferInstance
  let mFM : MeasurableSpace (FiniteMeasure ℂ) := inferInstance
  let mCoord : MeasurableSpace (Option (ℚ × ℚ) → ℝ≥0∞) := MeasurableSpace.pi
  let j (p : α × FiniteMeasure ℂ) := (p.1, gmcFiniteMeasureEval p.2)
  have hSigma : MeasurableSpace.comap j (mA.prod mCoord) = mA.prod mFM := by
    rw [MeasurableSpace.comap_prodMk, MeasurableSpace.prod, show mFM = MeasurableSpace.comap gmcFiniteMeasureEval mCoord from gmcFiniteMeasure_sigma_eq, MeasurableSpace.comap_comp]
    rfl
  have hInput : Measurable  fun p : α × FiniteMeasure ℂ => (p.1, (p.2 : Measure ℂ))  :=
    Measurable.prodMk measurable_fst (measurable_subtype_coe.comp measurable_snd)
  have hPull  :=
    hH.comp hInput
  have hPull' : @Measurable _ _
      (MeasurableSpace.comap j (mA.prod mCoord)) _
       fun p => H p.1 p.2  := by
    rw [hSigma]
    assumption
  obtain ⟨G, hG, hGfactor⟩ := hPull'.exists_eq_measurable_comp
  exact ⟨G, hG, fun a μ => congrFun hGfactor (a, μ)⟩

/-- Cameron–Martin for joint functionals of the test coordinates, one cutoff chaos and the limit
chaos: tilting by `L` multiplies the cutoff chaos by `exp (γ Cov(X_r(x), L))` and the limit chaos
by `exp (γ c)`. With `L = γ X_r(u)` and Tonelli this gives finite-cutoff rooting. -/
theorem equatorGFF_GMC_tilt_cutoff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) {L : Ω → ℝ} (hL : IsGaussianL2Limit P X L) {c : BoundedContinuousFunction ℂ ℝ} (hc : TendstoUniformly
      (fun r x => gaussianCovariance P (fun ω => Xc ω x r) L) c atTop) {r : ℝ} {H : (TestFn → ℝ) → Measure ℂ → Measure ℂ → ℝ≥0∞} (hH : Measurable (fun q : (TestFn → ℝ) × Measure ℂ × Measure ℂ =>
      H q.1 q.2.1 q.2.2)) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (L ω - gaussianVariance P L / 2)) *
        H (fun f => X ω f) (regularizedGMC P Xc γ r ω) (M ω) ∂P) =
      ∫⁻ ω, H (fun f => X ω f + gaussianCovariance P (fun ω => X ω f) L)
        ((regularizedGMC P Xc γ r ω).withDensity (fun x => ENNReal.ofReal (Real.exp
          (γ * gaussianCovariance P (fun ω => Xc ω x r) L))))
        ((M ω).withDensity (fun x => ENNReal.ofReal (Real.exp (γ * c x)))) ∂P := by
  classical
  obtain ⟨G, hG, hGfac⟩ := (show ∃ G : (TestFn → ℝ) × (Option _ → ℝ≥0∞) × (Option _ → ℝ≥0∞) → ℝ≥0∞, Measurable G ∧ ∀ (a : (TestFn → ℝ)) (μ ν : FiniteMeasure ℂ), H a (μ : Measure ℂ) (ν : Measure ℂ) = G (a, gmcFiniteMeasureEval μ, gmcFiniteMeasureEval ν) by
      obtain ⟨G₁, hG₁, hfac₁⟩ := gmc_measurable_factor_finiteEval_param
        (α := (TestFn → ℝ) × Measure ℂ) (fun p => H p.1 p.2) (by fun_prop)
      obtain ⟨G₂, hG₂, hfac₂⟩ := gmc_measurable_factor_finiteEval_param
        (α := (TestFn → ℝ) × (Option _ → ℝ≥0∞)) (fun p μ => G₁ ((p.1, μ), p.2)) (by fun_prop)
      refine ⟨fun q => G₂ ((q.1, q.2.2), q.2.1),
        by fun_prop, ?_⟩
      grind)
  obtain ⟨E, hE, hEae⟩ := (show ∃ E : (TestFn → ℝ) → (Option _ → ℝ≥0∞), Measurable E ∧ ∀ᵐ ω ∂P, gmcBoxEval (regularizedGMC P Xc γ r ω) = E _ by
      obtain ⟨Xr, hXr, hRaw⟩ := exists_raw_equatorGFF_circle_average_witness  hX
      obtain ⟨E, hE, hfac⟩ := (@Measurable.comp Ω _ _
                                 _ _ _ gmcBoxEval _ measurable_gmcBoxEval (regularizedGMC_raw_measurable_of_joint    (r := r) hX γ hXr (hRaw r))).exists_eq_measurable_comp
      refine ⟨E, hE, ?_⟩
      filter_upwards [regularizedGMC_ae_eq_of_circleAverage (X := X) (Xc := Xc) (Yc := Xr) P hX r γ hXc hXr] with ω hω
      rw [hω]
      exact congrFun hfac ω)
  exact (lintegral_congr_ae (by
      filter_upwards [hEae, regularizedGMC_finite_ae P X hX Xc hXc γ r] with ω hω hfin
      congr 1
      have h1 : H _ (regularizedGMC ..) (M ω) =
          _ :=
        hGfac (X ω) ⟨regularizedGMC .., hfin⟩ ⟨M ω, hM.1 ω⟩
      have e1 : gmcFiniteMeasureEval ⟨regularizedGMC .., hfin⟩ =
          E (X ω) := by
        assumption
      have e2 : gmcFiniteMeasureEval ⟨_, hM.1 ω⟩ = gmcBoxEval (M ω) :=
        (gmcBoxEval_eq_finiteMeasureEval).symm
      grind)).trans ((equatorGFF_GMC_tilt (P := P) (X := X) (γ := γ) (M := M) (Xc := Xc) (L := L) (c := c) (H := fun φ μ => G (φ, E φ, gmcBoxEval μ)) hX hXc hM hL hγ hγ2 hc (hG.comp (measurable_fst.prodMk ((hE.comp measurable_fst).prodMk
                                                                                      (measurable_gmcBoxEval.comp measurable_snd))))).trans (lintegral_congr_ae (by
      filter_upwards [(by
          classical
          let S : Set ((TestFn → ℝ) × Measure ℂ) :=
            {q | gmcBoxEval q.2 = E q.1} ∩ {q | q.2 Set.univ ≠ ⊤}
          let H₀ : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞ := fun φ μ => Sᶜ.indicator 1 (φ, μ)
          have hH₀ : Measurable (fun q : _ × _ => H₀ q.1 q.2) :=
            measurable_one.indicator (show MeasurableSet S by
              refine (measurableSet_eq_fun (measurable_gmcBoxEval.comp measurable_snd)
                (hE.comp measurable_fst)).inter ?_
              exact (measurableSet_singleton ⊤).compl.preimage
                ((Measure.measurable_coe MeasurableSet.univ).comp measurable_snd)).compl
          have hTilt := equatorGFF_tilted_test_regularizedGMC_cutoff_lintegral (P := P) (X := X) (Xc := Xc) (L := L) γ hX hXc r hL H₀ hH₀
          rw [show (∫⁻ ω, ENNReal.ofReal _ *
              H₀ _ _ ∂P) = 0 by
              rw [lintegral_eq_zero_iff']
              · filter_upwards [hEae, regularizedGMC_finite_ae P X hX Xc hXc γ r] with ω hω hfin
                have hmem : ((fun f => X ω f), regularizedGMC ..) ∈ S :=
                  ⟨hω, by simp⟩
                simp [H₀, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]
              · have hfield  :=
                  measurable_pi_iff.mpr (fun f => (hX.2 f).1)
                have hden : AEMeasurable
                    (fun ω => ENNReal.ofReal (Real.exp (_ - gaussianVariance P L / 2))) P :=
                  ((Real.measurable_exp.comp_aemeasurable
                    (hL.1.aestronglyMeasurable.aemeasurable.sub_const _))).ennreal_ofReal
                exact hden.mul (hH₀.comp (hfield.prodMk
                  (regularizedGMC_measurable (P := P) (X := X) (Xc := Xc) γ r hX hXc))).aemeasurable] at hTilt
          filter_upwards [((lintegral_eq_zero_iff (by
                 exact hH₀.comp ((measurable_pi_iff.mpr fun f => (hX.2 f).1.add_const _).prodMk ((measurable_measure_withDensity (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
                                                                                     ((continuous_gaussianCovariance_circle_of_IsGaussianL2Limit (P := P) (X := X) (Xc := Xc) (L := L) hX r hXc hL).measurable.const_mul γ)))).comp
                   (regularizedGMC_measurable (P := P) (X := X) (Xc := Xc) γ r hX hXc))))).mp hTilt.symm)] with ω hω
          have hmem : ((fun f => X ω f + gaussianCovariance P (fun ω' => X ω' f) L),
              (regularizedGMC P Xc γ r ω).withDensity fun x => ENNReal.ofReal
               (Real.exp (γ * gaussianCovariance P (fun ω' => Xc ω' x r) L))) ∈ S := by
            by_contra hnot
            have hone : H₀ (fun f => X ω f + gaussianCovariance P (fun ω' => X ω' f) L)
                ((regularizedGMC P Xc γ r ω).withDensity fun x => ENNReal.ofReal
                 (Real.exp (γ * gaussianCovariance P (fun ω' => Xc ω' x r) L))) = 1 := by
              simp [H₀, Set.indicator_of_mem (Set.mem_compl hnot)]
            rw [hω] at hone
            exact zero_ne_one hone
          assumption)] with ω hω
      have hfinR : IsFiniteMeasure _ := ⟨hω.2.lt_top⟩
      have hfinM : IsFiniteMeasure ((M ω).withDensity
          fun x => ENNReal.ofReal (Real.exp (γ * c x))) := by
        have := hM.1 ω
        apply isFiniteMeasure_withDensity
        have hpoint x : ENNReal.ofReal (Real.exp (γ * c x)) ≤
            ENNReal.ofReal (Real.exp (|γ| * ‖c‖)) := by
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          exact (le_abs_self _).trans ((abs_mul ..).trans_le (by
      gcongr
      exact (Real.norm_eq_abs _).symm.le.trans (c.norm_coe_le_norm x)))
        exact ne_of_lt (lt_of_le_of_lt ((lintegral_mono hpoint).trans (lintegral_const _).le)
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ..)))
      have h1 : H _
          ((regularizedGMC ..).withDensity _)
          ((M ω).withDensity _) =
          _ :=
        hGfac (fun f => X ω f + gaussianCovariance P (fun ω => X ω f) L) ⟨_, hfinR⟩ ⟨_, hfinM⟩
      have e1 : gmcFiniteMeasureEval ⟨_, hfinR⟩ =
          E (fun f => X ω f + gaussianCovariance P (fun ω => X ω f) L) := by
        rw [← hω.1]
        rfl
      have e2 : gmcFiniteMeasureEval ⟨_, hfinM⟩ =
          gmcBoxEval ((M ω).withDensity _) :=
        (gmcBoxEval_eq_finiteMeasureEval).symm
      grind)))

end DOZZ.Proofs
