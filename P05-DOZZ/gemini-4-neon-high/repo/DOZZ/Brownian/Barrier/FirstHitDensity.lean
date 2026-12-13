/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import DOZZ.Brownian.Barrier.FirstHitTilting
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The actual Gaussian first-hit lifetime density -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
namespace DOZZ.Proofs

/-- The scalar first-hit density, with its literal zero value off the positive time axis. -/
noncomputable def brownianFirstHitDensity (a β t : ℝ) : ℝ :=
  if 0 < t then β / t * (Real.sqrt (2 * Real.pi * t))⁻¹ *
    Real.exp (-β ^ 2 / (2 * t) + a * β - a ^ 2 * t / 2) else 0

/-- The first-hit density is nonnegative at every time for a nonnegative level. -/
theorem brownianFirstHitDensity_nonneg (a β t : ℝ) (hβ : 0 ≤ β) : 0 ≤ brownianFirstHitDensity a β t := by
  by_cases ht : 0 < t
  · simp only [brownianFirstHitDensity, ite_eq_left ht]; positivity
  · simp only [brownianFirstHitDensity, ite_eq_right ht, le_refl]

/-- The hitting density is jointly measurable in drift, level and time. -/
theorem measurable_brownianFirstHitDensity_joint :
    Measurable (fun z : ℝ × ℝ × ℝ => brownianFirstHitDensity z.1 z.2.1 z.2.2) := by
  classical
  unfold brownianFirstHitDensity
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd)) (by fun_prop) measurable_const

/-- Every nonnegative positive-drift first-hit lifetime test integrates against the literal hitting density. -/
theorem brownianPath_positiveDrift_firstHit_density_lintegral (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (a β : ℝ) (ha : 0 < a) (hβ : 0 < β)
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F (firstPassageTime (driftedBrownianPath a p) β : ℝ) ∂P) =
      ∫⁻ t, ENNReal.ofReal (brownianFirstHitDensity a β t) * F t := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hmD (a' : ℝ) : Measurable (brownianFirstHitDensity a' β) :=
    measurable_brownianFirstHitDensity_joint.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  let S : ℝ → ℝ := fun t => Real.sqrt (2 / Real.pi) * ∫ x in (0 : ℝ)..(β / Real.sqrt t), Real.exp (-x ^ 2 / 2)
  have hderiv (t : ℝ) (ht : 0 < t) : HasDerivAt S (-brownianFirstHitDensity 0 β t) t := by
    have hs0 : Real.sqrt t ≠ 0 := by positivity
    have hi := (((by fun_prop : Continuous fun x : ℝ => Real.exp (-x ^ 2 / 2)).integral_hasStrictDerivAt
      0 (β / Real.sqrt t)).hasDerivAt.comp t ((hasDerivAt_const t β).div (Real.hasDerivAt_sqrt ht.ne') hs0)).const_mul
      (Real.sqrt (2 / Real.pi))
    simp only [Function.comp_def, Pi.div_def] at hi
    change HasDerivAt S _ t at hi ⊢; convert hi using 1
    simp only [brownianFirstHitDensity, ite_eq_left ht, zero_mul, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, sub_zero]
    rw [show -(β / Real.sqrt t) ^ 2 / 2 = -β ^ 2 / (2 * t) by rw [div_pow, Real.sq_sqrt ht.le]; field_simp,
      Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), ← brownian_gaussian_normalization]
    field_simp [hs0, ht.ne']; rw [Real.sq_sqrt ht.le]; ring
  have hcont (t : ℝ) (ht : 0 < t) : ContinuousAt (brownianFirstHitDensity 0 β) t :=
    (by fun_prop (disch := positivity) : ContinuousAt (fun u : ℝ => β / u * (Real.sqrt (2 * Real.pi * u))⁻¹ *
      Real.exp (-β ^ 2 / (2 * u) + 0 * β - 0 ^ 2 * u / 2)) t).congr_of_eventuallyEq <| by
      filter_upwards [Ioi_mem_nhds ht] with u hu; simp only [brownianFirstHitDensity, ite_eq_left (show 0 < u from hu)]
  have hmτ : Measurable (firstPassageTime · β) := measurable_firstPassageTime β
  have hc : Measurable (fun t : ℝ≥0 => (t : ℝ)) := NNReal.continuous_coe.measurable
  have hzero : P.map (fun p => (firstPassageTime p β : ℝ)) =
      volume.withDensity (fun t => ENNReal.ofReal (brownianFirstHitDensity 0 β t)) := by
    set μ := P.map (fun p => (firstPassageTime p β : ℝ))
    set ν := volume.withDensity (fun t => ENNReal.ofReal (brownianFirstHitDensity 0 β t))
    have htail (t : ℝ) (ht : 0 < t) : μ.real (Ioi t) = S t := by
      let T : ℝ≥0 := ⟨t, ht.le⟩
      have hT : T ≠ 0 := fun he => ht.ne' (congrArg (fun u : ℝ≥0 => (u : ℝ)) he)
      dsimp only [μ]
      rw [Measure.real, Measure.map_apply (show Measurable (fun p : BrownianPath => (firstPassageTime p β : ℝ)) from hc.comp hmτ) measurableSet_Ioi,
        show (fun p : BrownianPath => (firstPassageTime p β : ℝ)) ⁻¹' Ioi t = {p | T < firstPassageTime p β} by ext p; rfl,
        brownianPath_zeroDrift_firstHit_tail_integral P hB β hβ T hT,
        ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ => (Real.exp_pos _).le))]
      dsimp [S]; rw [intervalIntegral.integral_of_le (by positivity : 0 ≤ β / Real.sqrt t), integral_Icc_eq_integral_Ioc]; rfl
    have hI (s t : ℝ) (hs : 0 < s) (hst : s < t) : μ (Ioc s t) = ν (Ioc s t) := by
      have hco : ContinuousOn (brownianFirstHitDensity 0 β) (Icc s t) :=
        fun u hu => (hcont u (hs.trans_le hu.1)).continuousWithinAt
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => by
          have hu' : u ∈ Icc s t := by simpa only [uIcc_of_le hst.le] using hu
          simpa only [Pi.neg_def, Pi.neg_apply, neg_neg] using (hderiv u (hs.trans_le hu'.1)).neg)
        (hco.intervalIntegrable_of_Icc hst.le)
      rw [intervalIntegral.integral_of_le hst.le] at hint
      have hreal : μ.real (Ioc s t) = S s - S t := by
        rw [← Ioi_sdiff_Ioi, measureReal_sdiff (Ioi_subset_Ioi hst.le) measurableSet_Ioi (measure_ne_top _ _),
          htail s hs, htail t (hs.trans hst)]
      calc μ (Ioc s t) = ENNReal.ofReal (μ.real (Ioc s t)) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ = ENNReal.ofReal (∫ u in Ioc s t, brownianFirstHitDensity 0 β u) := by
            rw [hreal, hint]; congr 1; ring
        _ = ν (Ioc s t) := by
            rw [withDensity_apply _ measurableSet_Ioc,
              ofReal_integral_eq_lintegral_ofReal (hco.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
                (ae_of_all _ fun u => brownianFirstHitDensity_nonneg 0 β u hβ.le)]
    have hδ (δ : ℝ) (hδ : 0 < δ) : μ.restrict (Ioi δ) = ν.restrict (Ioi δ) :=
      Measure.ext_of_Ioc' _ _ (fun _ _ _ => measure_ne_top _ _) fun c d hcd => by
        rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc]
        by_cases hd : δ < d
        · rw [show Ioc c d ∩ Ioi δ = Ioc (max c δ) d by ext t; simp [max_lt_iff]]
          exact hI _ _ (hδ.trans_le (le_max_right _ _)) (max_lt hcd hd)
        · rw [show Ioc c d ∩ Ioi δ = ∅ from eq_empty_iff_forall_notMem.mpr fun t ⟨ht, hδt⟩ =>
            (lt_of_lt_of_le hδt ht.2).not_ge (le_of_not_gt hd), measure_empty, measure_empty]
    have hμ0 : μ (Iic 0) = 0 := by
      dsimp only [μ]
      rw [Measure.map_apply (show Measurable (fun p : BrownianPath => (firstPassageTime p β : ℝ)) from hc.comp hmτ) measurableSet_Iic,
        measure_eq_zero_iff_ae_notMem]
      filter_upwards [brownianPath_zeroDrift_firstHit_ae P hB β hβ] with p hp
      exact not_le.mpr (NNReal.coe_pos.mpr hp.1)
    have hν0 : ν (Iic 0) = 0 := by
      rw [withDensity_apply _ measurableSet_Iic, lintegral_eq_zero_iff (hmD 0).ennreal_ofReal]
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
      simp only [brownianFirstHitDensity, ite_eq_right (not_lt.mpr ht), ENNReal.ofReal_zero, Pi.zero_apply]
    have hres (π : Measure ℝ) (hπ0 : π (Iic 0) = 0) : π.restrict (Ioi 0) = π :=
      Measure.restrict_eq_self_of_ae_mem <| by
        rwa [ae_iff, show {a : ℝ | a ∉ Ioi 0} = Iic 0 by ext a; simp]
    rw [← hres μ hμ0, ← hres ν hν0]
    refine Measure.ext fun A hA => ?_
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
    have hmono : Monotone (fun n : ℕ => A ∩ Ioi (1 / ((n : ℝ) + 1))) := fun n m hnm =>
      inter_subset_inter_right A (Ioi_subset_Ioi (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)))
    have hu : (⋃ n : ℕ, A ∩ Ioi (1 / ((n : ℝ) + 1))) = A ∩ Ioi 0 := by
      ext t; simp only [mem_iUnion, mem_inter_iff, mem_Ioi]
      exact ⟨fun ⟨n, ht, hε⟩ => ⟨ht, (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).trans hε⟩,
        fun ⟨ht, hp⟩ => let ⟨n, hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hp)).exists; ⟨n, ht, hn⟩⟩
    rw [← hu, hmono.measure_iUnion, hmono.measure_iUnion]; congr 1; funext n
    simpa only [Measure.restrict_apply hA] using congrArg (fun π : Measure ℝ => π A) (hδ (1 / ((n : ℝ) + 1)) (by positivity))
  have hmσ : Measurable (fun p => firstPassageTime (driftedBrownianPath a p) β) :=
    hmτ.comp (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id))
  have hpos : P.map (fun p => (firstPassageTime (driftedBrownianPath a p) β : ℝ)) =
      volume.withDensity (fun t => ENNReal.ofReal (brownianFirstHitDensity a β t)) := by
    let w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (a * β - a ^ 2 * t / 2))
    have hw : Measurable w := by dsimp [w]; fun_prop
    have hs : (P.map (fun p => firstPassageTime (driftedBrownianPath a p) β)).map (fun t : ℝ≥0 => (t : ℝ)) =
        P.map (fun p => (firstPassageTime (driftedBrownianPath a p) β : ℝ)) := by rw [Measure.map_map hc hmσ]; rfl
    have ht : (P.map (firstPassageTime · β)).map (fun t : ℝ≥0 => (t : ℝ)) =
        P.map (fun p => (firstPassageTime p β : ℝ)) := by rw [Measure.map_map hc hmτ]; rfl
    rw [← hs, brownianPath_firstHit_lifetime_map_tilt P hB a β ha hβ,
      show (fun t : ℝ≥0 => brownianGaussianLikelihood a t β) = fun t : ℝ≥0 => w (t : ℝ) from rfl,
      brownian_map_withDensity_comp _ _ hc w hw, ht,
      hzero, ← withDensity_mul volume (hmD 0).ennreal_ofReal hw]
    congr 1; funext t
    change ENNReal.ofReal (brownianFirstHitDensity 0 β t) * ENNReal.ofReal (Real.exp (a * β - a ^ 2 * t / 2)) = _
    rw [← ENNReal.ofReal_mul (brownianFirstHitDensity_nonneg 0 β t hβ.le)]
    congr 1; by_cases ht : 0 < t
    · simp only [brownianFirstHitDensity, ite_eq_left ht, zero_mul, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, sub_zero]
      rw [show -β ^ 2 / (2 * t) + a * β - a ^ 2 * t / 2 = -β ^ 2 / (2 * t) + (a * β - a ^ 2 * t / 2) by ring, Real.exp_add, mul_assoc]
    · simp only [brownianFirstHitDensity, ite_eq_right ht, zero_mul]
  calc _ = ∫⁻ t, F t ∂P.map (fun p => (firstPassageTime (driftedBrownianPath a p) β : ℝ)) :=
          (lintegral_map hF (hc.comp hmσ)).symm
    _ = ∫⁻ t, F t ∂volume.withDensity (fun t => ENNReal.ofReal (brownianFirstHitDensity a β t)) := by rw [hpos]
    _ = _ := lintegral_withDensity_eq_lintegral_mul volume (hmD a).ennreal_ofReal hF

/-- The hitting density has the literal heat-kernel form. -/
theorem brownianFirstHitDensity_heat (a β t : ℝ) (ht : 0 < t) :
    brownianFirstHitDensity a β t = β / t * brownianHeatDensity t β * Real.exp (a * β - a ^ 2 * t / 2) := by
  simp only [brownianFirstHitDensity, brownianHeatDensity, ite_eq_left ht]
  rw [show -β ^ 2 / (2 * t) + a * β - a ^ 2 * t / 2 = -β ^ 2 / (2 * t) + (a * β - a ^ 2 * t / 2) by ring, Real.exp_add]; ring

/-- The entrance density equals the hitting density times its Doob harmonic factor. -/
theorem conditionedPositiveEntranceDensity_eq_firstHit (a t β : ℝ)
    (ha : 0 < a) (ht : 0 < t) (hβ : 0 < β) :
    conditionedPositiveEntranceDensity a t β = conditionedH a β * brownianFirstHitDensity a β t / a := by
  have hnorm : (Real.sqrt (2 * Real.pi * t))⁻¹ / t = Real.sqrt (2 / Real.pi) / 2 * t ^ (-(3 / 2 : ℝ)) := by
    have hp : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    have hs : Real.sqrt t ≠ 0 := by positivity
    rw [Real.rpow_neg ht.le, show t ^ (3 / 2 : ℝ) = t * Real.sqrt t by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht, Real.rpow_one, ← Real.sqrt_eq_rpow],
      Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), ← brownian_gaussian_normalization]
    field_simp [hp, hs, ht.ne']
  have hsinh : conditionedH a β * Real.exp (a * β) = 2 * Real.sinh (a * β) := by
    rw [conditionedH, ite_eq_right ha.ne', Real.sinh_eq, sub_mul, one_mul,
      show Real.exp (-2 * a * β) * Real.exp (a * β) = Real.exp (-(a * β)) by rw [← Real.exp_add]; congr 1; ring]; ring
  rw [conditionedPositiveEntranceDensity, ite_eq_left (show 0 ≤ a ∧ 0 < t ∧ 0 < β from ⟨ha.le, ht, hβ⟩),
    ite_eq_right ha.ne', brownianFirstHitDensity, ite_eq_left ht,
    show -β ^ 2 / (2 * t) + a * β - a ^ 2 * t / 2 = (-β ^ 2 / (2 * t) - a ^ 2 * t / 2) + a * β by ring, Real.exp_add]
  have h1 : β / t * (Real.sqrt (2 * Real.pi * t))⁻¹ = Real.sqrt (2 / Real.pi) * t ^ (-(3 / 2 : ℝ)) * β / 2 := by
    rw [show β / t * (Real.sqrt (2 * Real.pi * t))⁻¹ = β * ((Real.sqrt (2 * Real.pi * t))⁻¹ / t) by ring, hnorm]; ring
  rw [h1]
  symm
  calc _ = (conditionedH a β * Real.exp (a * β)) * Real.sqrt (2 / Real.pi) * t ^ (-(3 / 2 : ℝ)) * β / 2 *
          Real.exp (-β ^ 2 / (2 * t) - a ^ 2 * t / 2) / a := by ring
    _ = _ := by rw [hsinh]; ring

end DOZZ.Proofs
