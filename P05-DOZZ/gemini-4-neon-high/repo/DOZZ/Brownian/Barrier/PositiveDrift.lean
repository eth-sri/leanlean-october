/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import DOZZ.Brownian.Barrier.GaussianTilting
public import DOZZ.Brownian.BarrierKernelBounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
namespace DOZZ.Proofs

theorem brownianPath_barrier_endpoint_integral (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (β : ℝ) (hβ : 0 < β)
    (T : ℝ≥0) (hT : T ≠ 0) (F : ℝ → ℝ) (hF : Measurable F)
    (hInt : Integrable (fun p => F (p T)) P) :
    (∫ p in {p : BrownianPath | ∀ u : ℝ≥0, u ≤ T → p u ≤ β}, F (p T) ∂P) =
      (∫ p in {p | p T < β}, F (p T) ∂P) - ∫ p in {p | β < p T}, F (2 * β - p T) ∂P := by
  let τ := cappedBrownianFirstPassage β T
  have hτ := cappedBrownianFirstPassage_isStoppingTime β T
  have hmτ := measurable_finite_brownian_stoppingTime _ τ hτ
  let H : Set BrownianPath := {p | τ p < T}
  let L : Set BrownianPath := {p | p T < β}
  let U : Set BrownianPath := {p | β < p T}
  have hH : MeasurableSet H := measurableSet_lt hmτ measurable_const
  have hL : MeasurableSet L := measurableSet_lt (ContinuousMap.measurable_eval T) measurable_const
  have hU : MeasurableSet U := measurableSet_lt measurable_const (ContinuousMap.measurable_eval T)
  have hae : {p : BrownianPath | ∀ u : ℝ≥0, u ≤ T → p u ≤ β} =ᵐ[P] L \ H := by
    have hn : ∀ᵐ p ∂P, (⨆ u : Iic T, p u) ≠ β := by
      rw [ae_iff]; simpa only [not_not] using brownianPath_runningMaximum_atom_zero P hB β hβ T hT
    filter_upwards [hn, brownianPath_crossing_ae_firstHit P hB β hβ T hT] with p hp hc
    have hce := Iff.of_eq hc
    refine propext ⟨fun h => ?_, fun ⟨_, hh⟩ u hu => by_contra fun hb => hh (hce.mp ⟨u, hu, (lt_of_not_ge hb).le⟩)⟩
    have hmax := lt_of_le_of_ne ((brownianPath_barrier_iff_runningMaximum p T β).mp h) hp
    exact ⟨(le_ciSup (brownianPath_Iic_bddAbove p T) ⟨T, le_rfl⟩).trans_lt hmax,
      fun hh => let ⟨u, hu, hβu⟩ := hce.mpr hh; (hβu.trans (le_ciSup (brownianPath_Iic_bddAbove p T) ⟨u, hu⟩)).not_gt hmax⟩
  have hsymm : (∫ p in H ∩ L, F (p T) ∂P) = ∫ p in U, F (2 * β - p T) ∂P := by
    let F' := (Iio β).indicator F
    have hF' : Measurable F' := hF.indicator measurableSet_Iio
    have hmV : Measurable (fun p => brownianShiftPath (τ p) p) :=
      continuous_brownianShiftPath.measurable.comp (hmτ.prodMk measurable_id)
    let S : Set (ℝ≥0 × BrownianPath) := {z | z.1 < T}
    let G : ℝ≥0 × BrownianPath → ℝ := S.indicator (fun z => F' (β + z.2 (T - z.1)))
    have hmG : Measurable G := (hF'.comp (measurable_const.add (measurable_brownianPath_evaluation.comp
      ((measurable_const.sub measurable_fst).prodMk measurable_snd)))).indicator (measurableSet_lt measurable_fst measurable_const)
    have hlaw := brownianPath_bounded_restart_joint_neg P hB τ hτ T (cappedBrownianFirstPassage_le β T)
      τ (measurable_finite_stoppingTime_stopped _ τ hτ)
    have hi : (∫ p, G (τ p, brownianShiftPath (τ p) p) ∂P) = ∫ p, G (τ p, -brownianShiftPath (τ p) p) ∂P := by
      rw [← integral_map (hmτ.prodMk hmV).aemeasurable hmG.aestronglyMeasurable, hlaw]
      exact integral_map (hmτ.prodMk hmV.neg).aemeasurable hmG.aestronglyMeasurable
    have hup : (fun p => G (τ p, brownianShiftPath (τ p) p)) =ᵐ[P] H.indicator (fun p => F' (p T)) := by
      filter_upwards [hB.eval_zero_ae_eq_zero] with p hp
      by_cases hτT : τ p < T
      · simp only [G, S, H, Set.indicator_apply, mem_ofPred_eq, ite_eq_left hτT]
        change F' (β + (p (τ p + (T - τ p)) - p (τ p))) = F' (p T)
        rw [add_tsub_cancel_of_le (cappedBrownianFirstPassage_le β T p),
          cappedBrownianFirstPassage_value β T p (hp ▸ hβ) hτT]; congr 1; ring
      · simp only [G, S, H, Set.indicator_apply, mem_ofPred_eq, ite_eq_right hτT]
    have hlo : (fun p => G (τ p, -brownianShiftPath (τ p) p)) =ᵐ[P] H.indicator (fun p => F' (2 * β - p T)) := by
      filter_upwards [hB.eval_zero_ae_eq_zero] with p hp
      by_cases hτT : τ p < T
      · simp only [G, S, H, Set.indicator_apply, mem_ofPred_eq, ite_eq_left hτT]
        change F' (β + -(p (τ p + (T - τ p)) - p (τ p))) = F' (2 * β - p T)
        rw [add_tsub_cancel_of_le (cappedBrownianFirstPassage_le β T p),
          cappedBrownianFirstPassage_value β T p (hp ▸ hβ) hτT]; congr 1; ring
      · simp only [G, S, H, Set.indicator_apply, mem_ofPred_eq, ite_eq_right hτT]
    have hs : (∫ p in H, F' (p T) ∂P) = ∫ p in H, F' (2 * β - p T) ∂P := by
      rw [← integral_indicator hH, ← integral_indicator hH]
      exact (integral_congr_ae hup).symm.trans (hi.trans (integral_congr_ae hlo))
    have hl : (fun p : BrownianPath => F' (p T)) = L.indicator (fun p => F (p T)) :=
      funext fun p => by simp only [F', L, Set.indicator_apply, mem_Iio, mem_ofPred_eq]
    have hu : (fun p : BrownianPath => F' (2 * β - p T)) = U.indicator (fun p => F (2 * β - p T)) :=
      funext fun p => by
        have : 2 * β - p T < β ↔ β < p T := ⟨fun h => by linarith, fun h => by linarith⟩
        simp only [F', U, Set.indicator_apply, mem_Iio, mem_ofPred_eq, this]
    rw [hl, hu, setIntegral_indicator hL, setIntegral_indicator hU] at hs
    refine hs.trans (setIntegral_congr_set ?_)
    filter_upwards [hB.eval_zero_ae_eq_zero] with p hp
    exact propext ⟨fun h => h.2, fun h => ⟨cappedBrownianFirstPassage_lt_of_terminal β T p (hp ▸ hβ) h, h⟩⟩
  rw [setIntegral_congr_set hae, show L \ H = L \ (H ∩ L) from Set.ext fun p => by simp,
    setIntegral_sdiff (hH.inter hL) hInt.integrableOn inter_subset_right, hsymm]

theorem brownianPath_endpoint_setIntegral (P : Measure BrownianPath)
    (hB : IsPreBrownianReal (fun t p => p t) P) (T : ℝ≥0)
    (S : Set ℝ) (hS : MeasurableSet S) (F : ℝ → ℝ) (hF : Measurable F) :
    (∫ p in {p | p T ∈ S}, F (p T) ∂P) = ∫ x in S, F x ∂gaussianReal 0 T := by
  rw [← (hB.hasLaw_eval T).map_eq]
  exact (setIntegral_map hS hF.aestronglyMeasurable (ContinuousMap.measurable_eval T).aemeasurable).symm

theorem brownianPath_barrier_killedDensity_integral (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (β : ℝ) (hβ : 0 < β)
    (T : ℝ≥0) (hT : T ≠ 0) (F : ℝ → ℝ) (hF : Measurable F)
    (hInt : Integrable F (gaussianReal 0 T))
    (hIntR : Integrable (fun x => F (2 * β - x)) (gaussianReal 0 T)) :
    (∫ p in {p : BrownianPath | ∀ u : ℝ≥0, u ≤ T → p u ≤ β}, F (p T) ∂P) =
      ∫ x in Iio β, (gaussianPDFReal 0 T x - gaussianPDFReal 0 T (2 * β - x)) * F x := by
  have hpdf_int : ∀ S, MeasurableSet S → ∀ G : ℝ → ℝ,
      (∫ x in S, G x ∂gaussianReal 0 T) = ∫ x in S, gaussianPDFReal 0 T x * G x := fun S hS G => by
    rw [gaussianReal_of_var_ne_zero 0 hT,
      setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_gaussianPDF 0 T)
        (ae_of_all _ fun _ => gaussianPDF_lt_top) G hS]
    simp only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul]
  have hpdf_i : ∀ G : ℝ → ℝ, Integrable G (gaussianReal 0 T) → Integrable (fun x => gaussianPDFReal 0 T x * G x) := fun G hG => by
    rw [gaussianReal_of_var_ne_zero 0 hT] at hG
    simpa only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 T)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)).mp hG
  have hp : (fun x : ℝ => 2 * β - x) ⁻¹' Iio β = Ioi β := by grind
  rw [brownianPath_barrier_endpoint_integral P hB β hβ T hT F hF
      (by simpa only [Function.comp_def] using (hB.hasLaw_eval T).integrable_comp hInt)]
  change (∫ p in {p | p T ∈ Iio β}, F (p T) ∂P) - (∫ p in {p | p T ∈ Ioi β}, F (2 * β - p T) ∂P) = _
  rw [brownianPath_endpoint_setIntegral P hB.toIsPreBrownianReal T (Iio β) measurableSet_Iio F hF,
    brownianPath_endpoint_setIntegral P hB.toIsPreBrownianReal T (Ioi β) measurableSet_Ioi
      (fun x => F (2 * β - x)) (hF.comp (measurable_const.sub measurable_id)),
    hpdf_int _ measurableSet_Iio, hpdf_int _ measurableSet_Ioi]
  have hr : (fun x => gaussianPDFReal 0 T x * F (2 * β - x)) =
      (fun x => gaussianPDFReal 0 T (2 * β - x) * F x) ∘ (fun x => 2 * β - x) := by grind
  have hiR : IntegrableOn (fun x => gaussianPDFReal 0 T (2 * β - x) * F x) (Iio β) :=
    ((volume.measurePreserving_sub_left (2 * β)).integrableOn_comp_preimage
      (Homeomorph.subLeft (2 * β)).measurableEmbedding).mp (hp ▸ hr ▸ (hpdf_i _ hIntR).integrableOn)
  have href : (∫ x in Ioi β, gaussianPDFReal 0 T x * F (2 * β - x)) =
      ∫ x in Iio β, gaussianPDFReal 0 T (2 * β - x) * F x := by
    have h := (volume.measurePreserving_sub_left (2 * β)).setIntegral_preimage_emb
      (Homeomorph.subLeft (2 * β)).measurableEmbedding (fun x => gaussianPDFReal 0 T (2 * β - x) * F x) (Iio β)
    rw [hp] at h; simpa only [sub_sub_cancel] using h
  rw [href, ← integral_sub (hpdf_i F hInt).integrableOn hiR]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

theorem integrable_real_brownianGaussianLikelihood (a : ℝ) (T : ℝ≥0) :
    Integrable (fun x => Real.exp (a * x - a ^ 2 * (T : ℝ) / 2)) (gaussianReal 0 T) := by
  have he : (fun x : ℝ => Real.exp (a * x - a ^ 2 * (T : ℝ) / 2)) =
      fun x => Real.exp (a * x) * Real.exp (-(a ^ 2 * (T : ℝ) / 2)) :=
    funext fun x => by rw [← Real.exp_add]; congr 1
  rw [he]; exact (integrable_exp_mul_gaussianReal a).mul_const _

theorem brownianPath_drift_barrier_endpoint_integral (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (a β : ℝ) (hβ : 0 < β)
    (T : ℝ≥0) (hT : T ≠ 0) :
    P {p | ∀ u : ℝ≥0, u ≤ T → p u + a * (u : ℝ) ≤ β} =
      ENNReal.ofReal ((∫ x in Iio β, Real.exp (a * x - a ^ 2 * (T : ℝ) / 2) ∂gaussianReal 0 T) -
        ∫ x in Ioi β, Real.exp (a * (2 * β - x) - a ^ 2 * (T : ℝ) / 2) ∂gaussianReal 0 T) := by
  let F : ℝ → ℝ := fun x => Real.exp (a * x - a ^ 2 * (T : ℝ) / 2)
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hiP : Integrable (fun p => F (p T)) P := by
    simpa only [Function.comp_def] using (hB.hasLaw_eval T).integrable_comp (integrable_real_brownianGaussianLikelihood a T)
  rw [brownian_drift_barrier_probability_likelihood P hB.toIsPreBrownianReal a β T hT]
  change (∫⁻ p in {p : BrownianPath | ∀ u : ℝ≥0, u ≤ T → p u ≤ β}, ENNReal.ofReal (F (p T)) ∂P) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hiP.integrableOn (ae_of_all _ fun _ => (Real.exp_pos _).le),
    brownianPath_barrier_endpoint_integral P hB β hβ T hT F hF hiP]
  congr 1
  change (∫ p in {p | p T ∈ Iio β}, F (p T) ∂P) - (∫ p in {p | p T ∈ Ioi β}, F (2 * β - p T) ∂P) = _
  rw [brownianPath_endpoint_setIntegral P hB.toIsPreBrownianReal T (Iio β) measurableSet_Iio F hF,
    brownianPath_endpoint_setIntegral P hB.toIsPreBrownianReal T (Ioi β) measurableSet_Ioi
      (fun x => F (2 * β - x)) (hF.comp (measurable_const.sub measurable_id))]

end DOZZ.Proofs
