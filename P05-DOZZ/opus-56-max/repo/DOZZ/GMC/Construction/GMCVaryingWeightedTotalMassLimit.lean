module

public import DOZZ.GMC.WeightedCutoff.Bound
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.GMC.GmcRootedMeasure

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Distributions ENNReal NNReal BoundedContinuousFunction

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

theorem tendstoInMeasure_add_of_sub {ι : Type*} {l : Filter ι} (f g : ι → Ω → ℝ) (y : Ω → ℝ) (hfg : TendstoInMeasure P (fun i ω => f i ω - g i ω) l (fun _ => 0)) (hgy : TendstoInMeasure P g l y) : TendstoInMeasure P f l y := by
  rw [tendstoInMeasure_iff_norm] at hfg hgy ⊢
  intro ε hε
  let δ  := ε / 2
  have hδ : 0 < δ := by positivity
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by simpa using (show Tendsto (fun i => P {ω | δ ≤ ‖f i ω - g i ω‖}) l (𝓝 0) by simp_all).add (hgy δ hδ))
  · simp
  · filter_upwards [] with i
    exact LE.le.trans (by
              apply measure_mono
              intro ω hω
              by_contra hnot
              rcases not_or.mp (by assumption) with ⟨h1, h2⟩
              have hsum : ‖f i ω - y ω‖ < ε := by
                calc
                  ‖f i ω - y ω‖ ≤ ‖f i ω - g i ω‖ + ‖g i ω - y ω‖ := Eq.trans_le (by simp) (norm_add_le _ _)
                  _ < ε := (add_lt_add (lt_of_not_ge h1) (lt_of_not_ge h2)).trans_eq (by ring)
              grind) (MeasureTheory.measure_union_le ..)

/-- For an `IsGMCOf` limit, the total cutoff mass under a uniformly convergent family of
nonnegative bounded-continuous weights converges in measure to the limit mass under the fixed
limiting weight. -/
theorem regularizedGMC_varyingWithDensity_univ_mass_tendstoInMeasure {X : Ω → Distr} (hX : IsEquatorGFF P X) {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) {γ : ℝ} {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {u : ℝ → BoundedContinuousFunction ℂ ℝ} (hu : ∀ r z, 0 ≤ u r z) {v : BoundedContinuousFunction ℂ ℝ} (hv : ∀ z, 0 ≤ v z) (hconv : TendstoUniformly (fun r z => u r z) v atTop) :
    TendstoInMeasure P
      (fun r ω => (((regularizedGMC P Xc γ r ω).withDensity
        (fun z => ENNReal.ofReal (u r z))) Set.univ).toReal) atTop
      (fun ω => ((M ω).withDensity
        (fun z => ENNReal.ofReal (v z)) Set.univ).toReal) := by
  let f : ℝ → Ω → ℝ := fun r ω => (((regularizedGMC P Xc γ r ω).withDensity
    fun z => ENNReal.ofReal (u r z)) Set.univ).toReal
  let y (ω : Ω) := ((M ω).withDensity
(fun z => ENNReal.ofReal (v z)) Set.univ).toReal
  simpa [f, y] using tendstoInMeasure_add_of_sub P f (fun r ω => (((regularizedGMC P Xc γ r ω).withDensity
                                   fun z => ENNReal.ofReal (v z)) Set.univ).toReal) y (by
      show TendstoInMeasure P (fun r ω => (((regularizedGMC P Xc γ r ω).withDensity fun z => ENNReal.ofReal (u r z)) Set.univ).toReal - (((regularizedGMC P Xc γ r ω).withDensity fun z => ENNReal.ofReal (v z)) Set.univ).toReal) atTop _
      let μ  := (regularizedGMC P Xc γ)
      let diff : ℝ → ℂ → ℝ := fun r z => |u r z - v z|
      let gap (r : ℝ) (ω : Ω) := ∫⁻ z, ENNReal.ofReal (diff r z) ∂μ r ω
      let refMass  := gmcReferenceMeasure Set.univ
      have hμMeas r  :=
        regularizedGMC_measurable (P := P) (X := X) (Xc := Xc) γ r hX hXc
      have hdiffMeas r : Measurable (fun z  => ENNReal.ofReal (diff r z)) := by
        fun_prop
      have hdiffBound r z : diff r z ≤ ‖_ - v‖ := (Real.norm_eq_abs _).symm.trans_le ((u r - v).norm_coe_le_norm z)
      have hnorm : Tendsto (fun r  => ‖u r - v‖) atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [((Metric.tendstoUniformly_iff.mp hconv) (ε / 2) (by linarith))] with r hr
        have hle : ‖u r - v‖ ≤ ε / 2 := by
          apply (BoundedContinuousFunction.norm_le (by linarith)).2
          intro z
          rw [Real.norm_eq_abs]
          exact le_of_lt (by simpa [Real.dist_eq, abs_sub_comm] using (hr z))
        have hstrict : ε / 2 < ε := by linarith
        have hle'  := lt_of_le_of_lt hle hstrict
        simp_all
      have hgapExpectation r :
          ∫⁻ ω, gap r ω ∂P = _ := regularizedGMC_lintegral_test_eq_reference (P := P) (X := X) (Xc := Xc) γ r hX hXc (hdiffMeas r)
      have hgapBound r :
          ∫⁻ z, ENNReal.ofReal (diff r z) ∂gmcReferenceMeasure ≤
            ENNReal.ofReal ‖u r - v‖ * refMass := by
        calc
          _ ≤
              ∫⁻ z, ENNReal.ofReal ‖u r - v‖ ∂gmcReferenceMeasure := by
                apply lintegral_mono
                intro z
                apply ENNReal.ofReal_le_ofReal <;> grind
          _ = _ := by rw [lintegral_const]
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      let den  := ENNReal.ofReal ε
      have hden0 : den ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
      have hdenTop : den ≠ ∞ := ENNReal.ofReal_ne_top
      have hrefTop : refMass ≠ ∞ := gmcReferenceMeasure_univ_ne_top
      have hprobT : Tendsto (fun r  =>
          (ENNReal.ofReal ‖u r - v‖ * refMass) / den) atTop (𝓝 0) := by
        have hOf  := (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
        have hmul' := ((ENNReal.continuous_mul_const hrefTop).tendsto
          _).comp hOf
        change Tendsto (fun r : ℝ => ENNReal.ofReal _ * refMass) atTop
          _ at hmul'
        have hmul : Tendsto (fun r : ℝ => ENNReal.ofReal ‖u r - v‖ * refMass)
            atTop (𝓝 0) := by simpa using hmul'
        have hdiv' := ((ENNReal.continuous_div_const den hden0).tendsto 0).comp hmul
        change Tendsto (fun r : ℝ => _ / den) atTop
          _ at hdiv'
        simpa using hdiv'
      have hεevent r : P {ω | ε ≤ |(
          (((μ r ω).withDensity fun z => ENNReal.ofReal (u r z)) Set.univ).toReal -
          (((μ r ω).withDensity fun z => ENNReal.ofReal (v z)) Set.univ).toReal)|} ≤
          (ENNReal.ofReal ‖u r - v‖ * refMass) / den := by
        have hfinite : ∀ᵐ ω ∂P, IsFiniteMeasure (μ r ω) := by
          have hmass : ∫⁻ ω, (μ r ω) Set.univ ∂P = gmcReferenceMeasure Set.univ := by
            simpa using regularizedGMC_lintegral_test_eq_reference (P := P) (X := X) (Xc := Xc) (φ := (fun _  => (1 : ℝ≥0∞))) γ r hX hXc measurable_const
          have htotalMeas  :=
            (Measure.measurable_coe MeasurableSet.univ).comp (hμMeas r)
          filter_upwards [ae_lt_top htotalMeas (by grind)] with ω hω
          exact ⟨hω⟩
        have hsub : ∀ᵐ ω ∂P,
            ε ≤ |(((μ r ω).withDensity fun z => ENNReal.ofReal (u r z)) Set.univ).toReal -
                (((μ r ω).withDensity fun z => ENNReal.ofReal (v z)) Set.univ).toReal| →
              ENNReal.ofReal ε ≤ gap r ω := by
          filter_upwards [hfinite] with ω hμfin hω
          have hmassU := weightedTotal_eq_integral (hu r) hμfin
          have hmassV := weightedTotal_eq_integral (w := v) hv hμfin
          have hdist := dist_integral_le_lintegral_edist
            ((@MemLp.of_bound ℂ ℝ _ 1 _ _ hμfin _
                (by fun_prop) _
                (ae_of_all _ (u r).norm_coe_le_norm)).integrable (by simp))
            ((@MemLp.of_bound ℂ ℝ _ 1 _ _ hμfin v
                v.continuous.measurable.aestronglyMeasurable _
                (ae_of_all _ v.norm_coe_le_norm)).integrable (by simp))
          rw [show (((μ r ω).withDensity _) Set.univ).toReal -
                (((μ r ω).withDensity _) Set.univ).toReal =
              ∫ z, u r z ∂μ r ω - ∫ z, v z ∂μ r ω by grind] at hω
          have hgapEdist : ∫⁻ z, edist (u r z) (v z) ∂μ r ω = gap r ω := by
            grind [edist_dist, Real.dist_eq]
          have hdist2 : dist (∫ z, u r z ∂μ r ω) (∫ z, v z ∂μ r ω) ≤
              (gap r ω).toReal := by
            grind
          exact (ENNReal.ofReal_le_iff_le_toReal (by
              apply ne_of_lt
              calc
                _ ≤ ∫⁻ z, ENNReal.ofReal ‖u r - v‖ ∂μ r ω := by
                  apply lintegral_mono
                  intro z
                  apply ENNReal.ofReal_le_ofReal <;> grind
                _ < ∞ := by
                  rw [lintegral_const]
                  grind [ENNReal.mul_lt_top, ENNReal.ofReal_lt_top, measure_ne_top])).2 (hω.trans (by assumption))
        have hmarkov : P {ω | ENNReal.ofReal ε ≤ gap r ω} ≤
            (∫⁻ ω, gap r ω ∂P) / den := by
          apply meas_ge_le_lintegral_div (by fun_prop)
          · assumption
          assumption
        exact ((measure_mono_ae hsub).trans hmarkov).trans (Eq.trans_le (by rw [hgapExpectation]) (ENNReal.div_le_div_right (hgapBound r) den))
      have hprob : Tendsto (fun r  => P {ω | ε ≤ |(
          (((μ r ω).withDensity fun z => ENNReal.ofReal (u r z)) Set.univ).toReal -
          (((μ r ω).withDensity fun z => ENNReal.ofReal (v z)) Set.univ).toReal)|})
          atTop (𝓝 0) := by
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
          tendsto_const_nhds hprobT
        · simp
        · exact Filter.Eventually.of_forall hεevent
      simpa using hprob) (by
      apply regularizedGMC_withDensity_univ_mass_tendstoInMeasure <;> assumption)

end DOZZ.Proofs
