/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Coupling.CylindricalIntegral
public import DOZZ.Brownian.WienerExists
public import DOZZ.Brownian.ConditionedEntranceProbability
public import DOZZ.Brownian.ConditionedFDDMeasure
public import DOZZ.GMC.FiniteGaussianTilt

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Topology Classical

namespace DOZZ.Proofs

theorem pi_gaussianReal_withDensity {n : ℕ} (m : Fin n → ℝ) (t : ℝ≥0) (ht : t ≠ 0) :
    Measure.pi (fun i => gaussianReal (m i) t) =
      (volume : Measure (Fin n → ℝ)).withDensity (fun z => ∏ i, gaussianPDF (m i) t (z i)) :=
  Measure.pi_eq fun S hS => by
    rw [withDensity_apply _ (MeasurableSet.univ_pi hS), ← lintegral_indicator (MeasurableSet.univ_pi hS)]
    let f : Fin n → ℝ → ℝ≥0∞ := fun i => (S i).indicator (gaussianPDF (m i) t)
    have hpoint (z : Fin n → ℝ) :
        (univ.pi S).indicator (fun z => ∏ i, gaussianPDF (m i) t (z i)) z = ∏ i, f i (z i) := by
      by_cases hz : ∀ i, z i ∈ S i
      · simp [f, Set.mem_univ_pi.mpr hz, hz]
      · obtain ⟨i, hi⟩ := not_forall.mp hz
        simp [f, show z ∉ univ.pi S from fun h => hi (Set.mem_univ_pi.mp h i),
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, hi])]
    simp_rw [hpoint]; rw [volume_pi, lintegral_pi_prod_fin n ℝ volume f fun i => (measurable_gaussianPDF _ _).indicator (hS i)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [gaussianReal_of_var_ne_zero _ ht, withDensity_apply _ (hS i), lintegral_indicator (hS i)]

noncomputable def radialGaussianConstant (t : ℝ) : ℝ := (Real.sqrt (2 * Real.pi * t))⁻¹ ^ 3

theorem three_gaussianPDF_product (a : ℝ) (t : ℝ≥0) (ht : t ≠ 0) (z : Fin 3 → ℝ) :
    (∏ i, gaussianPDF (if i = 0 then a * (t : ℝ) else 0) t (z i)) =
      ENNReal.ofReal (radialGaussianConstant t) *
        ENNReal.ofReal (Real.exp (-‖WithLp.toLp 2 z‖ ^ 2 / (2 * (t : ℝ)) -
          a ^ 2 * (t : ℝ) / 2)) * ENNReal.ofReal (Real.exp (a * z 0)) := by
  have hnorm : ‖WithLp.toLp 2 z‖ ^ 2 = (z 0) ^ 2 + ((z 1) ^ 2 + (z 2) ^ 2) := by
    simpa [Fin.sum_univ_succ] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 z)
  have htr : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  simp only [Fin.prod_univ_three, Fin.isValue, Fin.reduceEq, ite_true, ite_false, gaussianPDF, gaussianPDFReal, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by unfold radialGaussianConstant; positivity),
    ← ENNReal.ofReal_mul (by unfold radialGaussianConstant; positivity)]
  congr 1
  have heq : -(z 0 - a * (t : ℝ)) ^ 2 / (2 * (t : ℝ)) +
      (-(z 1) ^ 2 / (2 * (t : ℝ)) + -(z 2) ^ 2 / (2 * (t : ℝ))) =
      -‖WithLp.toLp 2 z‖ ^ 2 / (2 * (t : ℝ)) - a ^ 2 * (t : ℝ) / 2 + a * z 0 := by grind
  simp only [radialGaussianConstant]
  calc _ = (Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹ ^ 3 *
          Real.exp (-(z 0 - a * (t : ℝ)) ^ 2 / (2 * (t : ℝ)) +
            (-(z 1) ^ 2 / (2 * (t : ℝ)) + -(z 2) ^ 2 / (2 * (t : ℝ)))) := by rw [Real.exp_add, Real.exp_add]; ring
    _ = _ := by rw [heq, Real.exp_add]; ring

private theorem radialGaussianConstant_angular {t : ℝ} (ht : 0 < t) :
    (4 * Real.pi) * radialGaussianConstant t = 2 / (t * Real.sqrt (2 * Real.pi * t)) := by
  have hs : 0 < Real.sqrt (2 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  have hsq := Real.sq_sqrt (show 0 ≤ 2 * Real.pi * t by positivity)
  unfold radialGaussianConstant; generalize Real.sqrt (2 * Real.pi * t) = r at *; field_simp; nlinarith only [hsq]

theorem entranceDensity_eq_radialGaussian {a t y : ℝ} (ha : 0 < a) (ht : 0 < t) (hy : 0 < y) :
    conditionedPositiveEntranceDensity a t y =
      ((4 * Real.pi) * radialGaussianConstant t) *
        Real.exp (-y ^ 2 / (2 * t) - a ^ 2 * t / 2) * (y * Real.sinh (a * y) / a) := by
  have hcoeff : (4 * Real.pi) * radialGaussianConstant t = Real.sqrt (2 / Real.pi) * t ^ (-(3 / 2 : ℝ)) := by
    rw [radialGaussianConstant_angular ht]
    have hpower : t ^ (3 / 2 : ℝ) = t * Real.sqrt t := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht, Real.rpow_one, Real.sqrt_eq_rpow]
    have hroot : Real.sqrt (2 / Real.pi) = 2 / Real.sqrt (2 * Real.pi) :=
      (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2 <| by
        field_simp [Real.sqrt_ne_zero'.mpr (by positivity)]; rw [Real.sq_sqrt (by positivity)]
    rw [hroot, Real.rpow_neg ht.le, hpower, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]; field_simp
  rw [hcoeff, conditionedPositiveEntranceDensity]
  simp only [ha.le, ht, hy, and_self, ite_true, ha.ne', ite_false]; ring

theorem entranceDensity_zero_eq_radialGaussian {t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    conditionedPositiveEntranceDensity 0 t y =
      ((4 * Real.pi) * radialGaussianConstant t) * Real.exp (-y ^ 2 / (2 * t)) * y ^ 2 := by
  rw [conditionedPositiveEntranceDensity_zero_eq_heat ht hy, radialGaussianConstant_angular ht]
  simp only [brownianHeatDensity, ht, ite_true]; ring

theorem lintegral_entranceDensity_Ioi (F : ℝ → ℝ≥0∞) (a t : ℝ) :
    (∫⁻ y in Ioi (0 : ℝ), F y * ENNReal.ofReal (conditionedPositiveEntranceDensity a t y)) =
      ∫⁻ y, F y * ENNReal.ofReal (conditionedPositiveEntranceDensity a t y) :=
  setLIntegral_eq_of_support_subset fun y hy => by_contra fun hpos =>
    hy (by simp [conditionedPositiveEntranceDensity, hpos])

private theorem three_gaussian_norm_map_eq_entrance (a : ℝ) (ha : 0 ≤ a) (t : ℝ≥0) (ht : 0 < t) :
    (Measure.pi (fun i : Fin 3 => gaussianReal (if i = 0 then a * (t : ℝ) else 0) t)).map
      (fun z => ‖WithLp.toLp 2 z‖) = conditionedPositiveEntranceMeasure a t := by
  refine Measure.ext_of_lintegral fun F hF => ?_
  rw [lintegral_map hF (PiLp.continuous_toLp 2 _).norm.measurable,
    conditionedPositiveEntranceMeasure,
    lintegral_withDensity_eq_lintegral_mul volume (measurable_conditionedPositiveEntranceDensity_arg a t).ennreal_ofReal hF,
    show (∫⁻ y, ENNReal.ofReal (conditionedPositiveEntranceDensity a t y) * F y) =
      ∫⁻ y, F y * ENNReal.ofReal (conditionedPositiveEntranceDensity a t y) from lintegral_congr fun _ => mul_comm _ _,
    ← lintegral_entranceDensity_Ioi,
    pi_gaussianReal_withDensity _ t ht.ne',
    lintegral_withDensity_eq_lintegral_mul volume (by fun_prop) (hF.comp (PiLp.continuous_toLp 2 _).norm.measurable)]
  simp_rw [Pi.mul_apply, three_gaussianPDF_product a t ht.ne']
  let G := fun y => F y * ENNReal.ofReal (Real.exp (-y ^ 2 / (2 * (t : ℝ)) - a ^ 2 * (t : ℝ) / 2))
  have hG : Measurable G := hF.mul (by fun_prop)
  have hpull : (∫⁻ z : Fin 3 → ℝ, ENNReal.ofReal (radialGaussianConstant t) *
        ENNReal.ofReal (Real.exp (-‖WithLp.toLp 2 z‖ ^ 2 / (2 * (t : ℝ)) - a ^ 2 * (t : ℝ) / 2)) *
        ENNReal.ofReal (Real.exp (a * z 0)) * F ‖WithLp.toLp 2 z‖) =
      ENNReal.ofReal (radialGaussianConstant t) *
        ∫⁻ z : Fin 3 → ℝ, G ‖WithLp.toLp 2 z‖ * ENNReal.ofReal (Real.exp (a * z 0)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact lintegral_congr fun z => by dsimp only [G]; ring
  rw [hpull]
  rcases ha.eq_or_lt with rfl | hapos
  · simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, mul_one]
    rw [lintegral_three_radial_zero G hG, ← mul_assoc,
      ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    dsimp only [G]
    rw [entranceDensity_zero_eq_radialGaussian (show 0 < (t : ℝ) from ht) hy,
      ENNReal.ofReal_mul (by unfold radialGaussianConstant; positivity),
      ENNReal.ofReal_mul (by unfold radialGaussianConstant; positivity),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.pi)]; simp only [zero_pow two_ne_zero, zero_mul, zero_div, sub_zero]; ring
  · rw [lintegral_three_radial_exp G hG a hapos.ne', ← mul_assoc,
      ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    dsimp only [G]
    rw [entranceDensity_eq_radialGaussian hapos (show 0 < (t : ℝ) from ht) hy,
      ENNReal.ofReal_mul (by unfold radialGaussianConstant; positivity),
      ENNReal.ofReal_mul (by unfold radialGaussianConstant; positivity),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.pi)]; ring

theorem lintegral_three_gaussian_axis_transition (x : ℝ) (hx : 0 < x)
    (t : ℝ≥0) (ht : 0 < t) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F ‖WithLp.toLp 2 z‖ ∂Measure.pi (fun i : Fin 3 =>
      gaussianReal (if i = 0 then x else 0) t)) =
      ∫⁻ y, F y * ENNReal.ofReal (conditionedPositiveTransitionDensity 0 t x y) := by
  have htr : 0 < (t : ℝ) := ht
  have ha : 0 < x / (t : ℝ) := div_pos hx htr
  have hmean : x / (t : ℝ) * (t : ℝ) = x := div_mul_cancel₀ _ htr.ne'
  have h := three_gaussian_norm_map_eq_entrance (x / (t : ℝ)) ha.le t ht
  rw [hmean] at h
  rw [← lintegral_map hF (PiLp.continuous_toLp 2 _).norm.measurable, h, conditionedPositiveEntranceMeasure,
    lintegral_withDensity_eq_lintegral_mul volume (measurable_conditionedPositiveEntranceDensity_arg _ _).ennreal_ofReal hF]
  refine lintegral_congr fun y => ?_
  rw [mul_comm]
  by_cases hy : 0 < y
  · rw [conditionedPositiveEntranceDensity_eq_zeroDriftTransition ha htr hy, hmean]
  · simp [conditionedPositiveEntranceDensity, conditionedPositiveTransitionDensity, hy]

theorem negativeRogersPitmanWienerMeasure_lintegral_eval (a : ℝ) (ha : 0 ≤ a)
    (t : ℝ≥0) (ht : 0 < t) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F (p t) ∂negativeRogersPitmanWienerMeasure a) =
      ∫⁻ y, F (-y) * ENNReal.ofReal (conditionedPositiveEntranceDensity a t y) := by
  have hev : (negativeRogersPitmanWienerMeasure a).map (fun p => p t) =
      (conditionedPositiveEntranceMeasure a t).map Neg.neg := by
    rw [← three_gaussian_norm_map_eq_entrance a ha t ht, ← rogersPitmanWienerMeasure_eval_map,
      rogersPitmanWienerMeasure, negativeRogersPitmanWienerMeasure,
      rogersPitmanEntranceMeasure, negativeRogersPitmanEntranceMeasure,
      Measure.map_map (ContinuousMap.measurable_eval t) (measurable_negativeRogersPitmanPath a),
      Measure.map_map (ContinuousMap.measurable_eval t) (measurable_rogersPitmanPath a),
      Measure.map_map measurable_neg ((ContinuousMap.measurable_eval t).comp (measurable_rogersPitmanPath a))]; rfl
  rw [← lintegral_map hF (ContinuousMap.measurable_eval t), hev, lintegral_map hF measurable_neg,
    conditionedPositiveEntranceMeasure,
    lintegral_withDensity_eq_lintegral_mul volume (measurable_conditionedPositiveEntranceDensity_arg a t).ennreal_ofReal
      (hF.comp measurable_neg)]
  exact lintegral_congr fun _ => mul_comm _ _

theorem rogersPitmanVectorAt_norm_hasLaw (a : ℝ) (ha : 0 ≤ a) (t : ℝ≥0) (ht : 0 < t) :
    HasLaw (fun V : BrownianTriple => ‖rogersPitmanVectorAt a V t‖)
      (conditionedPositiveEntranceMeasure a t) wienerTripleMeasure :=
  HasLaw.comp ⟨(PiLp.continuous_toLp 2 _).norm.measurable.aemeasurable,
    three_gaussian_norm_map_eq_entrance a ha t ht⟩ (wienerTriple_drifted_eval_hasLaw a t)

end DOZZ.Proofs
