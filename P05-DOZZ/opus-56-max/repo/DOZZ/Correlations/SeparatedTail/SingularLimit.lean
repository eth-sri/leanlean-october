module

public import DOZZ.GMC.Construction.RootedMeasureKernel
public import DOZZ.Correlations.Symmetry.InversionSwap
public import DOZZ.GMC.Construction.GMCVertexTiltInputs
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.Correlations.Tails.ParameterIntegralLimit
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.GMC.FieldChaosNegativePower
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import DOZZ.GMC.SharpMoments.LimitWeightedFatou
public import DOZZ.GMC.SharpMoments.WeightedLocalRange
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.GMC.SharpMoments.WeightedTransfer
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import Mathlib.MeasureTheory.Measure.Prod
public import DOZZ.GMC.Construction.RootedMarkedL1Limit
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency
public import DOZZ.Statements.Complex.RealUpperTail

public section

open MeasureTheory Filter Topology ProbabilityTheory Metric Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M)
  {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) {a2 a3 : ℝ} (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
  {C : ℝ≥0∞}

include ha2 ha3

/-- Fatou passes a two-variable mixed moment bound through convergence in probability.
The same subsequence is used for both variables. No independence of the limits is needed. -/
theorem separatedTail_mixed_moment_le_of_tendstoInMeasure {f2 f3 : ℕ → Ω → ℝ≥0∞} {g2 g3 : Ω → ℝ≥0∞} (hf2 : ∀ n, AEMeasurable (f2 n) P) (hf3 : ∀ n, AEMeasurable (f3 n) P) (hfin2 : ∀ n, ∀ᵐ ω ∂P, f2 n ω ≠ ⊤) (hfin3 : ∀ n, ∀ᵐ ω ∂P, f3 n ω ≠ ⊤) (hgfin2 : ∀ᵐ ω ∂P, g2 ω ≠ ⊤) (hgfin3 : ∀ᵐ ω ∂P, g3 ω ≠ ⊤) (hconv2 : TendstoInMeasure P (fun n ω => (f2 n ω).toReal) atTop
       fun ω => (g2 ω).toReal ) (hconv3 : TendstoInMeasure P (fun n ω => (f3 n ω).toReal) atTop
       fun ω => (g3 ω).toReal ) (hbound : ∀ n,  ∫⁻ ω, f2 n ω ^ a2 * f3 n ω ^ a3 ∂P  ≤ C) :
     ∫⁻ ω, g2 ω ^ a2 * g3 ω ^ a3 ∂P  ≤ C := by
  obtain ⟨ns, hns, h2⟩ := hconv2.exists_seq_tendsto_ae
  obtain ⟨ms, _hms, h3⟩ := (hconv3.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  exact (((lintegral_congr_ae ((show ∀ᵐ ω ∂P, Tendsto
 (fun n => f2 (ns (ms n)) ω ^ a2 * f3 .. ^ a3) atTop
 _ by
 filter_upwards [h2, h3,  ae_all_iff.mpr hfin2 ,  ae_all_iff.mpr hfin3 , hgfin2, hgfin3]
   with ω h2ω h3ω hf2ω hf3ω hg2ω hg3ω
 have hreal := ENNReal.tendsto_ofReal (((Real.continuousAt_rpow_const _ a2 (Or.inr ha2)).tendsto.comp
                              (h2ω.comp _hms.tendsto_atTop)).mul ((Real.continuousAt_rpow_const _ a3 (Or.inr ha3)).tendsto.comp h3ω))
 grind [ENNReal.ofReal_mul, ENNReal.toReal_nonneg, ENNReal.toReal_rpow, ENNReal.ofReal_toReal, ENNReal.rpow_ne_top_of_nonneg]).mono fun ω hω => hω.liminf_eq.symm)).trans_le (lintegral_liminf_le' fun n => ((hf2 _).pow_const a2).mul (by fun_prop))).trans liminf_le_limsup).trans (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => hbound _))

include hX hγ hγ2 hM hXc

/-- The common-subsequence mixed Fatou lemma applies to any two bounded weights on bounded balls. -/
theorem separatedTail_bounded_weight_mixed_moment_limit_le {z2 z3 : ℂ} {w2 w3 : ℂ → ℝ≥0} (hw2 : Measurable w2) (hw3 : Measurable w3) {b2 b3 : ℝ≥0} (hb2 : ∀ y, w2 y ≤ b2) (hb3 : ∀ y, w3 y ≤ b3) (n₀ : ℕ) (hbound : ∀ n , n₀ ≤ n →
       ∫⁻ ω, (∫⁻ x in ball z2 1,  w2 (x-z2) 
        ∂regularizedGMC P Xc γ n ω)^a2 *
        (∫⁻ x in ball z3 1,  w3 (x-z3) 
          ∂regularizedGMC P Xc γ n ω)^a3 ∂P  ≤ C) :
     ∫⁻ ω, (∫⁻ x in ball z2 1,  w2 (x-z2)  ∂M ω)^a2 *
      (∫⁻ x in ball z3 1,  w3 (x-z3)  ∂M ω)^a3 ∂P  ≤ C := by
  have hm (z : ℂ) (w : ℂ → ℝ≥0) (hw : Measurable w) (n : ℕ) :
      AEMeasurable (fun ω => ∫⁻ x in ball z 1, (w (x-z) : ℝ≥0∞)
        ∂regularizedGMC P Xc γ ((n+n₀ : ℕ) : ℝ) ω) P := by
    have hwm := (hw.comp (measurable_id.sub_const z)).coe_nnreal_ennreal
    have h : Measurable (fun ω => ∫⁻ x, (ball z 1).indicator
        (fun x => (w (x-z) : _)) x ∂regularizedGMC P Xc γ ((n+n₀ : ℕ) : ℝ) ω) :=
      (Measure.measurable_lintegral (hwm.indicator isOpen_ball.measurableSet)).comp
        (regularizedGMC_measurable γ _ hX hXc)
    simpa only [lintegral_indicator isOpen_ball.measurableSet] using h.aemeasurable
  have hfin (z : ℂ) (w : ℂ → ℝ≥0) (b : ℝ≥0) (hb : ∀ y, w y ≤ b) (n : ℕ) :
      ∀ᵐ ω ∂P, (∫⁻ x in ball z 1, (w (x-z))
        ∂regularizedGMC P Xc γ (n+n₀ : ℕ) ω) ≠ ⊤ := by
    filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ (n+n₀ : ℕ)] with ω hω
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
      (weightedSetLIntegral_le_const_mul z 1 hb)
  have hgfin (z : ℂ) (w : ℂ → ℝ≥0) (b : ℝ≥0) (hb : ∀ y, w y ≤ b) :
      ∀ᵐ ω ∂P, (∫⁻ x in _, _ ∂M ω) ≠ ⊤ := ae_of_all P fun ω => by
                                                            have := hM.1 ω
                                                            exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (by simp))
                                                              (weightedSetLIntegral_le_const_mul z 1 hb)
  apply separatedTail_mixed_moment_le_of_tendstoInMeasure ha2 ha3 (by fun_prop) (by fun_prop) (hfin z2 w2 b2 hb2) (hfin z3 w3 b3 hb3) (hgfin z2 w2 b2 hb2) (hgfin z3 w3 b3 hb3) ((regularizedGMC_weighted_mass_tendstoInMeasure hX hγ hγ2 z2 hM 1 hXc hw2 hb2).comp (tendsto_add_atTop_nat n₀)) ((regularizedGMC_weighted_mass_tendstoInMeasure hX hγ hγ2 z3 hM 1 hXc hw3 hb3).comp (tendsto_add_atTop_nat n₀))
  bound

/-- Removing both root softenings preserves the mixed moment bound. The finite positive
marginal moments come from the GMC moment range
`DOZZ.equatorGFF_GMC_weighted_local_moment_range`; no limiting independence is asserted. -/
theorem separatedTail_singular_mixed_moment_le_of_cutoff {z2 z3 : ℂ} {α2 α3 : ℝ} (hα2 : 0 ≤ α2) (hα3 : 0 ≤ α3) (hf2 : ∀ᵐ ω ∂P, weightedGmcBallMass γ (M ω) α2 z2 1 ≠ ⊤) (hf3 : ∀ᵐ ω ∂P, weightedGmcBallMass γ (M ω) α3 z3 1 ≠ ⊤) (hbound : ∀ δ , 0 < δ → δ < 1/4 →
       ∫⁻ ω, cutoffWeightedGmcBallMass P Xc γ α2 z2 1 δ ω ^ a2 *
        cutoffWeightedGmcBallMass P Xc γ α3 z3 1 δ ω ^ a3 ∂P  ≤ C) :
     ∫⁻ ω, weightedGmcBallMass γ (M ω) α2 z2 1 ^ a2 *
      weightedGmcBallMass γ (M ω) α3 z3 1 ^ a3 ∂P  ≤ C := by
  let s (n : ℕ) := 1/((n : ℝ)+1)
  have hs n : 0 < s n := by positivity
  have hsanti : Antitone s := fun n m hnm =>
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  let f (n : ℕ) (ω : Ω) := (∫⁻ x in ball z2 1, ENNReal.ofReal ((‖x-z2‖+s n)^(-γ*α2)) ∂M ω)^a2 *
                           (∫⁻ x in ball z3 1, ENNReal.ofReal ((‖x-z3‖+s n)^(-γ*α3)) ∂M ω)^a3
  have hm n : AEMeasurable (f n) P :=
    ((gmc_setLIntegral_aemeasurable hX hγ hγ2 hM (limitWeightedFatou_ofReal_weight_measurable z2) isOpen_ball.measurableSet).pow_const a2).mul
    ((gmc_setLIntegral_aemeasurable hX hγ hγ2 hM (limitWeightedFatou_ofReal_weight_measurable z3) isOpen_ball.measurableSet).pow_const a3)
  exact (((lintegral_congr_ae ((show ∀ᵐ ω ∂P, Tendsto .. by
 filter_upwards [hf2,hf3] with ω h2 h3
 exact ENNReal.Tendsto.mul ((limitWeightedFatou_mass_tendsto hγ z2 hα2 1 hs hsanti tendsto_one_div_add_atTop_nhds_zero_nat).ennrpow_const a2) (Or.inr (ENNReal.rpow_ne_top_of_nonneg ha3 h3)) ((limitWeightedFatou_mass_tendsto hγ z3 hα3 1 hs hsanti tendsto_one_div_add_atTop_nhds_zero_nat).ennrpow_const a3)
   (Or.inr (ENNReal.rpow_ne_top_of_nonneg ha2 h2))).mono fun ω hω => hω.liminf_eq.symm)).trans_le (lintegral_liminf_le' hm)).trans liminf_le_limsup).trans (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n =>
  by
 have hs :=  hs n 
 obtain ⟨n₀, hn₀⟩ := limitWeightedFatou_exists_nat_exp_neg_le (lt_min hs (by norm_num : (0:ℝ)<1/8))
 refine separatedTail_bounded_weight_mixed_moment_limit_le hX hγ hγ2 hM hXc ha2 ha3  limitWeightedFatou_weight_measurable   limitWeightedFatou_weight_measurable  (limitWeightedFatou_weight_le (by nlinarith) hs) (limitWeightedFatou_weight_le (by nlinarith) hs) n₀ ?_
 intro n hn
 have hδ : 0 < Real.exp (-n) := Real.exp_pos _
 have hδs  := (hn₀ n hn).trans (min_le_left _ _)
 apply le_trans (lintegral_mono fun ω => mul_le_mul'
   (ENNReal.rpow_le_rpow (lintegral_mono fun x =>
     limitWeightedFatou_ofReal_rpow_le hδ (norm_nonneg _) hδs (by nlinarith)) ha2)
   (ENNReal.rpow_le_rpow (lintegral_mono fun x =>
     limitWeightedFatou_ofReal_rpow_le hδ (norm_nonneg _) hδs (by nlinarith)) ha3))
 simpa only [cutoffWeightedGmcBallMass, show Real.log (1/Real.exp (-n)) = n by simp] using hbound _ hδ (lt_of_le_of_lt
                           ((hn₀ n hn).trans (min_le_right _ _)) (by norm_num)) ))

end DOZZ.Proofs
