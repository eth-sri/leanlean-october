module

public import DOZZ.Correlations.Tails.ExponentialParameterTest
public import DOZZ.Correlations.Tails.OffCenterMultiplier
public import Mathlib.Probability.HasLaw
import DOZZ.Brownian.TwoSided.InverseMoments
public import DOZZ.Brownian.ReflectionExponentBounds
import DOZZ.Brownian.LastExitShiftLaw
import DOZZ.Brownian.Reflection.LastCut
public import DOZZ.Brownian.ConditionedFDDUniqueness
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Correlations.Tails.RandomScalarLimit
public import DOZZ.Correlations.Tails.WilliamsAuxiliaryLaw
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.GMC.Construction.GMCMeasurableVersion
public import DOZZ.Statements.Complex.ComplexPolydisc

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V] {P : Measure Ω} {X : Ω → Distr}
  {γ : ℝ} {M : Ω → Measure ℂ} {θ : Ω → V}

theorem source_last_exit_mono_prod_ae [IsProbabilityMeasure P] {ν : ℝ} (c : ℝ) (hν : 0 < ν) {D : Ω → BrownianPath} (hD : IsNegativeConditionedBrownianProcess P D ν) :
    ∀ᵐ q  ∂(brownianMaximumReferenceLaw ν).prod P,
      c ≤ q.1 → negativeLastExitTime (D q.2) c ≤ negativeLastExitTime (D q.2) q.1 := by
  let μ := brownianMaximumReferenceLaw ν
  let : IsProbabilityMeasure μ := isProbabilityMeasure_brownianMaximumReferenceLaw hν
  have hDL : HasLaw D _ P := ⟨hD.1,rfl⟩
  have hl := (indepFun_iff_hasLaw_prodMk_prod measurePreserving_fst.hasLaw (hDL.comp (measurePreserving_snd (μ := μ) (ν := P)).hasLaw)).mp
    (indepFun_prod₀ measurable_id.aemeasurable hD.1)
  have hp : ∀ᵐ q ∂(brownianMaximumReferenceLaw ν).prod (P.map D), c ≤ q.1 → negativeLastExitTime q.2 c ≤ negativeLastExitTime q.2 q.1 := by
      apply (Measure.ae_prod_iff_ae_ae (by
          apply MeasurableSet.imp (by measurability)
          exact measurableSet_le (measurable_negativeLastExitTime_joint.comp
            (measurable_const.prodMk measurable_snd)) measurable_negativeLastExitTime_joint)).mpr
      filter_upwards [ show ∀ᵐ m ∂brownianMaximumReferenceLaw ν, 0 < m by
          rw [ae_iff]
          simp
          change brownianMaximumReferenceLaw ν (Set.Iic 0) = 0
          rw [brownianMaximumReferenceLaw, withDensity_apply _ measurableSet_Iic]
          apply lintegral_eq_zero_of_ae_eq_zero
          filter_upwards [ae_restrict_mem measurableSet_Iic] with m hm
          simp [ite_eq_right (not_lt.mpr hm)] ] with m hm
      by_cases hc : c ≤ m
      · exact (show ∀ᵐ p ∂ P.map D , negativeLastExitTime p c ≤ negativeLastExitTime p m by
            have hlaw := negativeConditioned_postLastExit_law hν hD.2 hm
            have hp : ∀ᵐ p ∂(P.map D).map (negativeConditionedPostLastExitPath m), ∀ t : ℝ≥0, p t ≤ 0 := by
              rw [hlaw.2]
              have hrat : ∀ᵐ p ∂ Measure.map D P , ∀ q :  {q : ℚ // 0 < (q : ℝ)} ,
                  p ⟨(q : ℝ), q.property.le⟩ < 0 := by
                rw [ae_all_iff]
                intro q
                exact ae_negativeConditionedPath_eval_lt_zero hD.2 q.property
              filter_upwards [hrat, hD.2.2.2.1] with p hpRat hp0
              intro t
              by_cases ht : t = 0
              · grind
              · have htpos : 0 < (t : ℝ) := by positivity
                have hpositive (q : ℚ) : ∀ hq : 0 < (q : ℝ),
                    0 ≤ (-p) ⟨(q : ℝ), hq.le⟩ := by
                  intro hq
                  have hq' := hpRat ⟨q, hq⟩
                  exact neg_nonneg.mpr hq'.le
                have hcont := (continuous_path_ge_iff_rational_ge 0 0 (by norm_num)).2
                  (by
                    assumption)
                simp_all
            filter_upwards [ (ae_map_iff hlaw.1 (show IsClosed _ by
                simp only [Set.ofPred_forall]
                apply isClosed_iInter
                intro t
                apply isClosed_le <;> fun_prop).measurableSet).mp hp ] with p hp
            rcases lt_or_eq_of_le hc with hlt | heq
            · have hhit (u : ℝ≥0) (hu : p u = -c) : u ≤ negativeLastExitTime p m := by
                by_contra hnot
                have h := hp (u-negativeLastExitTime p m)
                change p _+m ≤ 0 at h
                rw [add_tsub_cancel_of_le (lt_of_not_ge hnot).le, hu] at h
                linarith
              apply (negativeLastExitTime_le_iff_no_future_visit  _ c ⟨negativeLastExitTime .., hhit⟩).mpr
              grind
            grind).mono
          fun _ h => fun _ => h
      simp_all
  grind [hl.map_eq, ae_of_ae_map, hl.aemeasurable]

/-- Clip the globally continuous reference potential outside the insertion disk. -/
def boundedPinCoefficient (z : ℂ) : BoundedContinuousFunction ℂ ℝ :=
  let v := 2 * Real.log ‖z‖
  let b := 1 / |v|
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => max (-b) (min b ((Real.log (normPlus (z+x))-Real.log ‖z‖)/v)))
    (continuous_const.max (continuous_const.min
      (((continuous_const.max (continuous_const.add continuous_id).norm).log
        (fun _ => by positivity)).sub continuous_const |>.div_const v))) b (fun x => by
      rw [Real.norm_eq_abs]
      apply abs_le.mpr
      have hb : 0 ≤ b := by dsimp [b]; positivity
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)

/-- On the full closed unit disk this is exactly the local regression coefficient. -/
theorem bounded_pin_coefficient_eq {z : ℂ} (x : ℂ) (hz : 2 ≤ ‖z‖) (hx : ‖x‖ ≤ 1) :
    boundedPinCoefficient z x = localPinCoefficient z x := by
  have hnorm : 1 ≤ ‖z+x‖ := by
    grind [norm_sub_norm_le, sub_add_cancel_left, norm_neg]
  have hcb  :=
    (local_pin_coefficient_bound hz hx).trans (div_le_div_of_nonneg_right hx (offCenter_pin_variance_pos z hz).le)
  change max (-(1 / |2 * Real.log _|))
    (min (1 / |2 * Real.log _|)
      (_/(2 * _))) = _
  grind [normPlus, localPinCoefficient]

variable (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (hM : IsGMCOf P X γ M)
  (hθ : AEMeasurable θ P)

include hX hγ hγ2 hM hθ

/-- Random parameters may depend on the field. Extended-real integrals need no
integrability assumption, including at an insertion singularity. -/
theorem gmc_parameter_lintegral_aemeasurable {F : V × ℂ → ℝ≥0∞} (hF : Measurable F) :
    AEMeasurable (fun ω => ∫⁻ x, F (θ ω, x) ∂M ω) P := by
  obtain ⟨N, hNm, hNf, hMN⟩ :=
    equatorGFF_GMC_measurable_version hX hγ hγ2 hM
  let Nf : Ω → FiniteMeasure ℂ := fun ω => ⟨N ω, hNf ω⟩
  have hNfm : Measurable Nf := Measurable.subtype_mk hNm
  have hm := (measurable_lintegral_finiteMeasure_parameter hF).comp_aemeasurable
    (hθ.prodMk hNfm.aemeasurable)
  change AEMeasurable (fun ω => ∫⁻ x, F (θ ω, x) ∂N ω) P at hm
  apply hm.congr
  filter_upwards [hMN] with ω hω
  rw [hω]

/-- The real integral of a nonnegative integrable random test is measurable on the
actual GMC version, even when its parameter is correlated with the field. -/
theorem gmc_parameter_integral_aemeasurable {F : V × ℂ → ℝ} (hF : Measurable F) (hF0 : ∀ v x, 0 ≤ F (v,x)) (hFi : ∀ ω, Integrable (fun x => F (θ ω,x)) (M ω)) :
    AEMeasurable (fun ω => ∫ x, F (θ ω,x) ∂M ω) P := by
  have heq ω : (∫⁻ x, ENNReal.ofReal (F (θ ω,x)) ∂M ω).toReal =
      ∫ x, F (θ ω,x) ∂M ω := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hFi ω)
      (ae_of_all _ (hF0 _)), ENNReal.toReal_ofReal
        (integral_nonneg (hF0 _))]
  simpa only [heq] using (gmc_parameter_lintegral_aemeasurable      (F := fun p => ENNReal.ofReal _) hX hγ hγ2 hM hθ (ENNReal.measurable_ofReal.comp hF)).ennreal_toReal

end DOZZ.Proofs
