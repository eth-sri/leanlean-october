/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import DOZZ.Brownian.Williams.EntranceLimit
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
/-! # Williams disintegration on bounded continuous finite cylinders -/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
namespace DOZZ.Proofs

/-- Factorization also holds on every strictly ordered positive absolute schedule. -/
theorem brownianPath_williams_continuous_ordered_lintegral (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν)
    (Q : Measure BrownianPath) (hQ : IsNegativeConditionedBrownianLaw ν Q)
    (F : ℝ × StoppedBrownianPath → ℝ≥0∞) (hF : Continuous F)
    (n : ℕ) (ts : Fin (n+1) → ℝ≥0) (ht0 : ∀ i, 0 < ts i) (hts : StrictMono ts)
    (φ : (Fin (n+1) → ℝ) → ℝ≥0∞) (hφ : Continuous φ)
    (KF KG : ℝ≥0∞) (hKF : KF ≠ ∞) (hKG : KG ≠ ∞)
    (hFb : ∀ z, F z ≤ KF) (hGb : ∀ ys, φ ys ≤ KG) :
    (∫⁻ p, F (driftedBrownianMaximum ν p,brownianPreMaximumSegment ν p)*
        φ (fun i => brownianPostMaximumPath ν p (ts i)) ∂P) =
      (∫⁻ m, ∫⁻ p, F (m,positiveDriftFirstHitSegment ν m p) ∂P ∂brownianMaximumReferenceLaw ν)*
        (∫⁻ q, φ (fun i => q (ts i)) ∂Q) := by
  classical
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let _ := hQ.2.1
  let _ := isProbabilityMeasure_brownianMaximumReferenceLaw hν
  let ds := brownianFirstHitElapsed (n + 1) ts
  have hds := brownianFirstHitElapsed_pos (n + 1) ts ht0 hts
  have htsEq : ∀ i, brownianFirstHitTimes (n + 1) ds i = ts i :=
    fun i => congrFun (brownianFirstHitTimes_elapsed n ts hts.monotone) i
  suffices hcyl : (∫⁻ p, F (driftedBrownianMaximum ν p, brownianPreMaximumSegment ν p) *
      φ (fun i => brownianPostMaximumPath ν p (brownianFirstHitTimes (n + 1) ds i)) ∂P) =
    (∫⁻ m, ∫⁻ p, F (m, positiveDriftFirstHitSegment ν m p) ∂P ∂brownianMaximumReferenceLaw ν) *
      (∫⁻ q, φ (fun i => q (brownianFirstHitTimes (n + 1) ds i)) ∂Q) by
    simpa only [htsEq] using hcyl
  let G : BrownianPath → ℝ≥0∞ := fun q => φ (fun i => q (brownianFirstHitTimes (n + 1) ds i))
  have hG : Continuous G := hφ.comp (continuous_pi fun _ => continuous_eval_const _)
  let fut : ℝ × BrownianPath → BrownianPath := fun z =>
    driftedBrownianPath (-ν) (brownianShiftPath (firstPassageTime (driftedBrownianPath (-ν) z.2) z.1) z.2)
  have hfut : Measurable fut :=
    continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk
      (continuous_brownianShiftPath.measurable.comp
        ((measurable_firstPassageTime_joint.comp (measurable_fst.prodMk
          (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_snd)))).prodMk measurable_snd)))
  let lvl : ℝ × BrownianPath → ℝ≥0∞ := fun z =>
    F (z.1, positiveDriftFirstHitSegment (-ν) z.1 z.2) * G (fut z)
  have hlvl : Measurable lvl :=
    (hF.measurable.comp (measurable_fst.prodMk (measurable_positiveDriftFirstHitSegment_joint (-ν)))).mul (hG.measurable.comp hfut)
  let band : ℝ → ℝ × BrownianPath → ℝ≥0∞ := fun ε =>
    {z | 0 < z.1 ∧ z.1 ≤ driftedBrownianMaximum ν z.2 ∧ driftedBrownianMaximum ν z.2 < z.1 + ε}.indicator lvl
  let avg : ℝ → ℝ × BrownianPath → ℝ≥0∞ := fun ε =>
    {z | 0 < driftedBrownianMaximum ν z.2 - ε * z.1}.indicator fun z => lvl (driftedBrownianMaximum ν z.2 - ε * z.1, z.2)
  let K : ℝ → ℝ≥0∞ := fun m => ∫⁻ p, F (m, positiveDriftFirstHitSegment ν m p) ∂P
  have hK : Measurable K :=
    (hF.measurable.comp (measurable_fst.prodMk (measurable_positiveDriftFirstHitSegment_joint ν))).lintegral_prod_right'
  let L : ℝ≥0∞ := ∫⁻ m in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-2 * ν * m)) * K m
  have href : (∫⁻ m, K m ∂brownianMaximumReferenceLaw ν) = ENNReal.ofReal (2 * ν) * L := by
    have hd : Measurable (fun m : ℝ => ENNReal.ofReal (if 0 < m then 2 * ν * Real.exp (-2 * ν * m) else 0)) :=
      ((show Measurable (fun m : ℝ => 2 * ν * Real.exp (-2 * ν * m)) by fun_prop).ite
        (measurableSet_lt measurable_const measurable_id) measurable_const).ennreal_ofReal
    rw [brownianMaximumReferenceLaw, lintegral_withDensity_eq_lintegral_mul _ hd hK]
    simp only [Pi.mul_apply]
    rw [show (fun m : ℝ => ENNReal.ofReal (if 0 < m then 2 * ν * Real.exp (-2 * ν * m) else 0) * K m) =
        (Ioi (0 : ℝ)).indicator (fun m => ENNReal.ofReal (2 * ν) * (ENNReal.ofReal (Real.exp (-2 * ν * m)) * K m)) from
        funext fun m => by
          by_cases hm : 0 < m
          · rw [ite_eq_left hm, ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * ν),
              Set.indicator_of_mem (show m ∈ Ioi (0 : ℝ) from hm), mul_assoc]
          · simp [hm, Set.indicator_of_notMem (show m ∉ Ioi (0 : ℝ) from hm)],
      lintegral_indicator measurableSet_Ioi, lintegral_const_mul _ (by fun_prop)]
  have htwo : ENNReal.ofReal (2 * ν) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hL : L ≠ ∞ := by
    have hrf : (∫⁻ m, K m ∂brownianMaximumReferenceLaw ν) ≠ ∞ := ne_top_of_le_ne_top hKF <|
      (lintegral_mono fun m => (lintegral_mono fun _ => hFb _).trans_eq (by rw [lintegral_const, measure_univ, mul_one])).trans_eq
        (by rw [lintegral_const, measure_univ, mul_one])
    rw [show L = (ENNReal.ofReal (2 * ν))⁻¹ * (∫⁻ m, K m ∂brownianMaximumReferenceLaw ν) by
      rw [href, ← mul_assoc, ENNReal.inv_mul_cancel htwo ENNReal.ofReal_ne_top, one_mul]]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr htwo) hrf
  let μ : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
  have hμ : μ univ = 1 := by rw [Measure.restrict_apply_univ, Real.volume_Ico]; norm_num
  have hM := aemeasurable_driftedBrownianMaximum P hB ν hν
  have havgM (ε : ℝ) : AEMeasurable (avg ε) (μ.prod P) := by
    have hl : AEMeasurable (fun z : ℝ × BrownianPath => driftedBrownianMaximum ν z.2 - ε * z.1) (μ.prod P) :=
      (hM.comp_snd (μ := μ)).sub (measurable_const.mul measurable_fst).aemeasurable
    exact (hlvl.comp_aemeasurable (hl.prodMk measurable_snd.aemeasurable)).indicator₀
      (nullMeasurableSet_lt aemeasurable_const hl)
  have havgEq (ε : ℝ) (hε : 0 < ε) :
      (∫⁻ u in Ico (0 : ℝ) 1, ∫⁻ p, avg ε (u, p) ∂P) =
        (ENNReal.ofReal ε)⁻¹ * ENNReal.ofReal (conditionedH ν ε) *
          (∫⁻ q, G q ∂brownianBelowConditionedLaw P ν ε) * L := by
    have hbandM : AEMeasurable (band ε) ((volume : Measure ℝ).prod P) :=
      hlvl.aemeasurable.indicator₀
        ((nullMeasurableSet_lt aemeasurable_const measurable_fst.aemeasurable).inter
          ((nullMeasurableSet_le measurable_fst.aemeasurable (hM.comp_snd (μ := volume))).inter
            (nullMeasurableSet_lt (hM.comp_snd (μ := volume)) (measurable_fst.add measurable_const).aemeasurable)))
    have hpath (p : BrownianPath) : (∫⁻ m, band ε (m, p)) = ENNReal.ofReal ε * (∫⁻ u in Ico (0 : ℝ) 1, avg ε (u, p)) := by
      have hh : Measurable (fun m => band ε (m, p)) :=
        (hlvl.comp (measurable_id.prodMk measurable_const)).indicator
          ((measurableSet_lt measurable_const measurable_id).inter
            ((measurableSet_le measurable_id (measurable_const (a := driftedBrownianMaximum ν p))).inter
              (measurableSet_lt (measurable_const (a := driftedBrownianMaximum ν p)) (measurable_id.add measurable_const))))
      have haff : (∫⁻ m, band ε (m, p)) = ENNReal.ofReal ε * ∫⁻ u, band ε (driftedBrownianMaximum ν p - ε * u, p) := by
        calc _ = ∫⁻ m, band ε (driftedBrownianMaximum ν p + m, p) := (lintegral_add_left_eq_self _ _).symm
          _ = ENNReal.ofReal |(-ε)| * ∫⁻ u, band ε (driftedBrownianMaximum ν p + (-ε) * u, p) := by
              conv_lhs => rw [← Real.smul_map_volume_mul_left (a := -ε) (neg_ne_zero.mpr hε.ne')]
              have h1 : Measurable (fun a : ℝ => band ε (driftedBrownianMaximum ν p + a, p)) :=
                hh.comp (measurable_const.add measurable_id)
              have h2 : Measurable (fun x : ℝ => -ε * x) := measurable_const.mul measurable_id
              rw [lintegral_smul_measure, lintegral_map h1 h2]; rfl
          _ = _ := by simp only [abs_neg, abs_of_pos hε, neg_mul, ← sub_eq_add_neg]
      rw [haff, ← lintegral_indicator measurableSet_Ico]
      congr 1; refine lintegral_congr fun u => ?_
      have hiff : (0 < driftedBrownianMaximum ν p - ε * u ∧
          driftedBrownianMaximum ν p - ε * u ≤ driftedBrownianMaximum ν p ∧
          driftedBrownianMaximum ν p < (driftedBrownianMaximum ν p - ε * u) + ε) ↔
          (u ∈ Ico 0 1 ∧ 0 < driftedBrownianMaximum ν p - ε * u) :=
        ⟨fun ⟨hp, hlo, hhi⟩ => ⟨⟨by nlinarith, by nlinarith⟩, hp⟩,
          fun ⟨⟨hu0, hu1⟩, hp⟩ => ⟨hp, by nlinarith, by nlinarith⟩⟩
      simp only [band, avg, Set.indicator_apply, Set.mem_ofPred_eq, hiff]
      by_cases hu : u ∈ Ico (0 : ℝ) 1 <;> by_cases hp : 0 < driftedBrownianMaximum ν p - ε * u <;> simp [hu, hp]
    have hbi : (∫⁻ m, ∫⁻ p, band ε (m, p) ∂P) =
        ENNReal.ofReal (conditionedH ν ε) * (∫⁻ q, G q ∂brownianBelowConditionedLaw P ν ε) * L := by
      have he (m : ℝ) : (∫⁻ p, band ε (m, p) ∂P) =
          (Ioi (0 : ℝ)).indicator (fun m => ENNReal.ofReal (conditionedH ν ε) *
            (∫⁻ q, G q ∂brownianBelowConditionedLaw P ν ε) * (ENNReal.ofReal (Real.exp (-2 * ν * m)) * K m)) m := by
        by_cases hm : 0 < m
        · have hs : NullMeasurableSet {p | m ≤ driftedBrownianMaximum ν p ∧ driftedBrownianMaximum ν p < m + ε} P :=
            (nullMeasurableSet_le aemeasurable_const hM).inter (nullMeasurableSet_lt hM aemeasurable_const)
          rw [show (fun p => band ε (m, p)) = {p | m ≤ driftedBrownianMaximum ν p ∧ driftedBrownianMaximum ν p < m + ε}.indicator
              (fun p => F (m, positiveDriftFirstHitSegment (-ν) m p) * G (fut (m, p))) from
              funext fun p => by
                by_cases h : m ≤ driftedBrownianMaximum ν p ∧ driftedBrownianMaximum ν p < m + ε <;>
                  simp [band, lvl, hm, h],
            lintegral_indicator₀ hs,
            brownianPath_williams_thinBand_lintegral P hB ν m ε hν hm hε
              (fun z => F (m, z)) (hF.measurable.comp (measurable_const.prodMk measurable_id)) G hG.measurable,
            Set.indicator_of_mem (show m ∈ Ioi (0 : ℝ) from hm)]
          ring
        · simp [band, hm]
      simp_rw [he]
      rw [lintegral_indicator measurableSet_Ioi, lintegral_const_mul _ (by fun_prop)]
    have he : (∫⁻ m, ∫⁻ p, band ε (m, p) ∂P) = ENNReal.ofReal ε * (∫⁻ u in Ico (0 : ℝ) 1, ∫⁻ p, avg ε (u, p) ∂P) := by
      rw [lintegral_lintegral_swap (f := fun m p => band ε (m, p)) hbandM]
      simp_rw [hpath]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_lintegral_swap (f := fun u p => avg ε (u, p)) (havgM ε)]
    rw [hbi] at he
    calc _ = (ENNReal.ofReal ε)⁻¹ * (ENNReal.ofReal ε * (∫⁻ u in Ico (0 : ℝ) 1, ∫⁻ p, avg ε (u, p) ∂P)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hε).ne' ENNReal.ofReal_ne_top, one_mul]
      _ = _ := by rw [← he]; ring
  let xs : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hxs (k : ℕ) : 0 < xs k := one_div_pos.mpr (by positivity)
  have hxlim : Tendsto xs atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hleft : Tendsto (fun k => ∫⁻ u in Ico (0 : ℝ) 1, ∫⁻ p, avg (xs k) (u, p) ∂P) atTop
      (𝓝 (∫⁻ p, F (driftedBrownianMaximum ν p, brownianPreMaximumSegment ν p) * G (brownianPostMaximumPath ν p) ∂P)) := by
    let T : BrownianPath → ℝ≥0∞ := fun p =>
      F (driftedBrownianMaximum ν p, brownianPreMaximumSegment ν p) * G (brownianPostMaximumPath ν p)
    have hT : AEMeasurable T P :=
      (hF.measurable.comp_aemeasurable (hM.prodMk (aemeasurable_brownianPreMaximumSegment P hB ν hν))).mul
        (hG.measurable.comp_aemeasurable (aemeasurable_brownianPostMaximumPath P hB ν hν))
    have hmaxPos : ∀ᵐ p ∂P, 0 < driftedBrownianMaximum ν p := by
      apply (ae_iff_measure_eq (nullMeasurableSet_lt aemeasurable_const hM)).mpr
      rw [measure_univ]
      change P ((driftedBrownianMaximum ν) ⁻¹' Ioi (0 : ℝ)) = 1
      rw [← Measure.map_apply_of_aemeasurable hM measurableSet_Ioi,
        brownianPath_globalMaximum_Ioi P hB ν 0 hν le_rfl]
      simp
    have hconv : ∀ᵐ z ∂μ.prod P, Tendsto (fun k => avg (xs k) z) atTop (𝓝 (T z.2)) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ico),
        Measure.quasiMeasurePreserving_snd.ae hmaxPos,
        Measure.quasiMeasurePreserving_snd.ae (brownianPath_firstHitSegment_tendsto_preMaximum_ae P hB ν hν),
        Measure.quasiMeasurePreserving_snd.ae (brownianPath_firstHitFuture_tendsto_postMaximum_ae P hB ν hν)]
        with z hu hMp hpre hpost
      let cs : ℕ → ℝ := fun k => driftedBrownianMaximum ν z.2 - xs k * z.1
      have hcs (k : ℕ) : cs k ≤ driftedBrownianMaximum ν z.2 := sub_le_self _ (mul_nonneg (hxs k).le hu.1)
      have hclim : Tendsto cs atTop (𝓝 (driftedBrownianMaximum ν z.2)) := by
        simpa only [zero_mul, sub_zero] using tendsto_const_nhds.sub (hxlim.mul_const z.1)
      refine (ENNReal.Tendsto.mul (hF.continuousAt.tendsto.comp (hclim.prodMk_nhds (hpre cs hcs hclim)))
        (Or.inr (ne_top_of_le_ne_top hKG (hGb _)))
        (hG.continuousAt.tendsto.comp (hpost cs hcs hclim))
        (Or.inr (ne_top_of_le_ne_top hKF (hFb _)))).congr' ?_
      filter_upwards [hclim.eventually (Ioi_mem_nhds hMp)] with k hk
      simp only [avg, Set.indicator_apply, Set.mem_ofPred_eq, cs] at hk ⊢
      rw [ite_eq_left hk]; rfl
    have hd := tendsto_lintegral_of_dominated_convergence' (fun _ => KF * KG) (fun k => havgM (xs k))
      (fun k => ae_of_all _ fun z => by
        by_cases hz : 0 < driftedBrownianMaximum ν z.2 - xs k * z.1
        · simpa only [avg, Set.indicator_apply, Set.mem_ofPred_eq, hz, ite_true, lvl] using mul_le_mul' (hFb _) (hGb _)
        · simp only [avg, Set.indicator_apply, Set.mem_ofPred_eq, hz, ite_false]; exact zero_le)
      (by rw [lintegral_const, ← Set.univ_prod_univ, Measure.prod_prod, hμ, measure_univ, one_mul, mul_one]
          exact ENNReal.mul_ne_top hKF hKG) hconv
    have hout (k : ℕ) : (∫⁻ z, avg (xs k) z ∂μ.prod P) = ∫⁻ u in Ico (0 : ℝ) 1, ∫⁻ p, avg (xs k) (u, p) ∂P :=
      lintegral_prod _ (havgM (xs k))
    have htout : (∫⁻ z, T z.2 ∂μ.prod P) = ∫⁻ p, T p ∂P := by
      rw [lintegral_prod_symm _ hT.comp_snd]; simp [lintegral_const, hμ]
    simpa only [hout, htout] using hd
  have hr : Tendsto (fun k => (ENNReal.ofReal (xs k))⁻¹ * ENNReal.ofReal (conditionedH ν (xs k)))
      atTop (𝓝 (ENNReal.ofReal (2 * ν))) := by
    have hd : HasDerivAt (conditionedH ν) (2 * ν) 0 := by
      have h1 : HasDerivAt (fun x : ℝ => 1 - Real.exp (-2 * ν * x)) (2 * ν) 0 := by
        have h0 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (((hasDerivAt_id (0 : ℝ)).const_mul (-2 * ν)).exp)
        have hfeq : ((fun _ : ℝ => (1 : ℝ)) - fun x => Real.exp (-2 * ν * id x)) = fun x => 1 - Real.exp (-2 * ν * x) := rfl
        rw [hfeq] at h0
        convert h0 using 1
        simp
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp [conditionedH, hν.ne'])
    have hratio : Tendsto (fun ε => conditionedH ν ε / ε) (𝓝[>] (0 : ℝ)) (𝓝 (2 * ν)) := by
      have hh := hd.tendsto_slope_zero_right
      simp only [zero_add, smul_eq_mul] at hh
      change Tendsto (fun t : ℝ => t⁻¹ * (conditionedH ν t - conditionedH ν 0)) (𝓝[>] 0) (𝓝 (2 * ν)) at hh
      simp only [conditionedH, ite_eq_right hν.ne', mul_zero, Real.exp_zero, sub_self, sub_zero] at hh
      convert hh using 1; funext t; simp only [conditionedH, ite_eq_right hν.ne', div_eq_mul_inv]; ring
    convert ENNReal.tendsto_ofReal (hratio.comp (tendsto_nhdsWithin_iff.mpr ⟨hxlim, Eventually.of_forall hxs⟩)) using 1
    funext k; dsimp only [Function.comp_def]; rw [ENNReal.ofReal_div_of_pos (hxs k), div_eq_mul_inv, mul_comm]
  have hJ := brownianBelowConditionedLaw_tendsto_entrance_cylinder P hB ν hν Q hQ xs hxs hxlim
    (n + 1) ds hds φ hφ KG hKG hGb
  have hJfin : (∫⁻ q, G q ∂Q) ≠ ∞ := ne_top_of_le_ne_top hKG
    ((lintegral_mono fun _ => hGb _).trans_eq (by rw [lintegral_const, measure_univ, mul_one]))
  have hright : Tendsto (fun k => ∫⁻ u in Ico (0 : ℝ) 1, ∫⁻ p, avg (xs k) (u, p) ∂P) atTop
      (𝓝 (ENNReal.ofReal (2 * ν) * (∫⁻ q, G q ∂Q) * L)) := by
    simpa only [fun k => havgEq (xs k) (hxs k)] using
      ENNReal.Tendsto.mul_const (ENNReal.Tendsto.mul hr (Or.inr hJfin) hJ (Or.inr ENNReal.ofReal_ne_top)) (Or.inr hL)
  rw [tendsto_nhds_unique hleft hright, href]; ring

end DOZZ.Proofs
