module

public import DOZZ.GMC.SharpMoments.InverseKahane
public import DOZZ.GMC.Construction.GMCIntensityAdapter
public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.GMC.Moments.ExactScaleBallMass
public import DOZZ.GMC.SharpMoments.LaplaceTail
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Complex.RealUpperTail

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- Fatou: a cutoff-uniform bound on an extended moment of a bounded set mass passes to every
`IsGMCOf` limit, for every real order. -/
theorem gmcMassMoment_le_of_cutoff_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) {A : Set ℂ} (hA : MeasurableSet A) (R : ℝ) (hAR : A ⊆ Metric.closedBall 0 R) {p : ℝ} {C : ℝ≥0∞} (hbound : ∀ r , 0 ≤ r → gmcMassMoment P (regularizedGMC P Xc γ r) A p ≤ C) :
    gmcMassMoment P M A p ≤ C := by
  have hfmeas n : Measurable ((fun n ω => (regularizedGMC P Xc γ n ω A).toReal) n) := measurable_regularizedGMC_apply_toReal hX hXc hA ..
  refine le_trans (le_of_eq ?_) (lintegral_ennreal_rpow_le_of_tendstoInMeasure  (p := p) C (by
                        intro ε hε
                        by_cases hεtop : ε = ⊤
                        · simp_all
                        · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
                              simpa using  ENNReal.Tendsto.div_const ((equatorGFF_GMC_bounded_mass_l1_of_uniform_L1 hX hγ hγ2 hA hM hXc hAR).comp tendsto_natCast_atTop_atTop) (Or.inr hε.ne') )
                            (fun _ => zero_le) (by
                              intro n
                              refine le_trans (measure_mono ?_) (meas_ge_le_lintegral_div (ENNReal.measurable_ofReal.comp_aemeasurable (continuous_abs.measurable.comp_aemeasurable
                                                                                             ((hfmeas n).aemeasurable.sub (ENNReal.measurable_toReal.comp_aemeasurable
                                                                                                                             (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM A hA))))) hε.ne' hεtop)
                              intro ω hω
                              change ε ≤ _ at hω
                              rwa [edist_dist, Real.dist_eq] at hω)) (fun n =>
                              (ENNReal.continuous_rpow_const.measurable.comp
                                (ENNReal.measurable_ofReal.comp ((hfmeas n).max measurable_const))).aemeasurable) (by simp) (by
                        intro n
                        refine le_trans (le_of_eq ?_) (hbound n (Nat.cast_nonneg n))
                        apply lintegral_congr_ae
                        filter_upwards [(regularizedGMC_finite_ae P X hX Xc hXc γ) n] with ω hω
                        grind [ENNReal.toReal_nonneg, ENNReal.ofReal_toReal, measure_ne_top]))
  apply lintegral_congr
  intro ω
  have  := hM.1 ω
  simp

end DOZZ.Proofs
