/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Coupling.RadialTiltDensity
public import DOZZ.Brownian.Coupling.GaussianRadius
public import DOZZ.Brownian.Lateral.BrownianWindowExponential
public import DOZZ.Brownian.WienerExists
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Exponential moments of the conditioned entrance path
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace DOZZ.Proofs

/-- Every value of a negative conditioned path is nonpositive, almost surely and simultaneously
for all times. -/
theorem isNegativeConditionedBrownianLaw_ae_nonpos {ν : ℝ} {Q : Measure BrownianPath}
    (hQ : IsNegativeConditionedBrownianLaw ν Q) : ∀ᵐ p ∂Q, ∀ t : ℝ≥0, p t ≤ 0 := by
  rw [negativeConditionedBrownianLaw_eq_wiener ν hQ, negativeRogersPitmanWienerMeasure,
    negativeRogersPitmanEntranceMeasure]
  have hclosed : IsClosed {p : BrownianPath | ∀ t : ℝ≥0, p t ≤ 0} := by
    rw [show {p : BrownianPath | ∀ t : ℝ≥0, p t ≤ 0} = ⋂ t : ℝ≥0, {p : BrownianPath | p t ≤ 0} by ext; simp]
    exact isClosed_iInter fun t => isClosed_le (continuous_eval_const t) continuous_const
  rw [ae_map_iff (measurable_negativeRogersPitmanPath ν).aemeasurable hclosed.measurableSet]
  exact ae_of_all _ fun V t => by simpa [negativeRogersPitmanPath] using rogersPitmanPath_nonneg ν V t

private lemma entranceDensity_le_gaussian {ν t y : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (hy : 0 ≤ y) :
    conditionedPositiveEntranceDensity ν t y ≤
      Real.sqrt (2 / Real.pi) * t ^ (-(3 / 2 : ℝ)) * y ^ 2 * Real.exp (-(y - ν * t) ^ 2 / (2 * t)) := by
  rcases hy.eq_or_lt with rfl | hy'
  · simp [conditionedPositiveEntranceDensity]
  · unfold conditionedPositiveEntranceDensity; simp only [hν, ht, hy', and_self, ite_true]
    rcases hν.eq_or_lt with rfl | hν'
    · simp only [ite_true, zero_mul, sub_zero]; rw [Real.rpow_neg ht.le]; exact le_of_eq (by field_simp)
    · simp only [hν'.ne', ite_false]
      have hsinh : Real.sinh (ν * y) / ν ≤ y * Real.exp (ν * y) := by
        rw [div_le_iff₀ hν', Real.sinh_eq]
        have h1 : 1 - 2 * (ν * y) ≤ Real.exp (-(2 * (ν * y))) := Real.one_sub_le_exp_neg _
        have h2 : Real.exp (-(ν * y)) = Real.exp (ν * y) * Real.exp (-(2 * (ν * y))) := by
          rw [← Real.exp_add]; ring_nf
        nlinarith [mul_le_mul_of_nonneg_left (show 1 - Real.exp (-(2 * (ν * y))) ≤ 2 * (ν * y) by linarith)
          (Real.exp_pos (ν * y)).le]
      have hexp : Real.exp (ν * y) * Real.exp (-y ^ 2 / (2 * t) - ν ^ 2 * t / 2) =
          Real.exp (-(y - ν * t) ^ 2 / (2 * t)) := by rw [← Real.exp_add]; congr 1; field_simp; ring
      have hK : 0 ≤ Real.sqrt (2 / Real.pi) := Real.sqrt_nonneg _
      have hT : 0 < t ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos ht _
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsinh (show 0 ≤ Real.sqrt (2 / Real.pi) *
        t ^ (-(3 / 2 : ℝ)) * y by positivity)) (Real.exp_nonneg (-y ^ 2 / (2 * t) - ν ^ 2 * t / 2))
      nlinarith [hexp]

private lemma entranceDensity_le_maxwell (ν t y : ℝ) (ht : 0 < t) :
    conditionedPositiveEntranceDensity ν t y ≤ Real.sqrt (2 / Real.pi) * t ^ (-(3 / 2 : ℝ)) * y ^ 2 := by
  by_cases h : 0 ≤ ν ∧ 0 < y
  · have hexp : Real.exp (-(y - ν * t) ^ 2 / (2 * t)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by rw [neg_div]; linarith [show 0 ≤ (y - ν * t) ^ 2 / (2 * t) by positivity])
    have hK : 0 ≤ Real.sqrt (2 / Real.pi) := Real.sqrt_nonneg _
    have hT : 0 < t ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos ht _
    exact (entranceDensity_le_gaussian h.1 ht h.2.le).trans
      ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (mul_one _))
  · rw [show conditionedPositiveEntranceDensity ν t y = 0 by
      unfold conditionedPositiveEntranceDensity; simp [ht, h]]
    positivity

private lemma lintegral_sq_exp_neg {b : ℝ} (hb : 0 < b) :
    (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ 2 * Real.exp (-(b * y)))) = ENNReal.ofReal (2 / b ^ 3) := by
  have hint : IntegrableOn (fun y : ℝ => y ^ 2 * Real.exp (-(b * y))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2) (b := b) (by norm_num) one_pos hb).congr_fun
      (fun y _ => by simp) measurableSet_Ioi
  have hval : (∫ y in Ioi (0 : ℝ), y ^ 2 * Real.exp (-(b * y))) = 2 / b ^ 3 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := b) (by norm_num) hb
    have hΓ : Real.Gamma 3 = 2 := by
      have := Real.Gamma_nat_eq_factorial 2
      rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num] at this; rw [this]; rfl
    rw [hΓ, show (1 / b) ^ (3 : ℝ) = 1 / b ^ 3 by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; simp] at h
    rw [show 2 / b ^ 3 = 1 / b ^ 3 * 2 by ring, ← h]
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ => by
      simp only [show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two]
  rw [← hval, ← ofReal_integral_eq_lintegral_ofReal hint]
  exact ae_of_all _ fun y => mul_nonneg (sq_nonneg y) (Real.exp_nonneg _)

private lemma lintegral_exp_eq_entrance {ν a : ℝ} {Q : Measure BrownianPath}
    (hQ : IsNegativeConditionedBrownianLaw ν Q) (t : ℝ≥0) (ht : 0 < t) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (a * p t)) ∂Q) =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(a * y)) * conditionedPositiveEntranceDensity ν (t : ℝ) y) := by
  rw [negativeConditionedBrownianLaw_eq_wiener ν hQ,
    negativeRogersPitmanWienerMeasure_lintegral_eval ν hQ.1 t ht (fun x => ENNReal.ofReal (Real.exp (a * x))) (by fun_prop),
    ← lintegral_entranceDensity_Ioi]
  exact setLIntegral_congr_fun measurableSet_Ioi fun y _ => by
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]; congr 2; ring_nf

/-- One-time exponential moment of the negative conditioned path: decay `t^{-3/2}`, uniformly in
the drift. -/
theorem isNegativeConditionedBrownianLaw_exp_eval_le {ν a : ℝ} (ha : 0 < a)
    {Q : Measure BrownianPath} (hQ : IsNegativeConditionedBrownianLaw ν Q)
    (t : ℝ≥0) (ht : 0 < t) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (a * p t)) ∂Q) ≤
      ENNReal.ofReal (Real.sqrt (2 / Real.pi) * (2 / a ^ 3) * (t : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have htr : (0 : ℝ) < t := ht
  rw [lintegral_exp_eq_entrance hQ t ht]
  calc _ ≤ ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal
        (Real.sqrt (2 / Real.pi) * (t : ℝ) ^ (-(3 / 2 : ℝ)) * (y ^ 2 * Real.exp (-(a * y)))) :=
        setLIntegral_mono' measurableSet_Ioi fun y _ => ENNReal.ofReal_le_ofReal <|
          (mul_le_mul_of_nonneg_left (entranceDensity_le_maxwell ν t y htr) (Real.exp_nonneg _)).trans_eq (by ring)
    _ = ENNReal.ofReal (Real.sqrt (2 / Real.pi) * (t : ℝ) ^ (-(3 / 2 : ℝ))) *
        ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ 2 * Real.exp (-(a * y))) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact setLIntegral_congr_fun measurableSet_Ioi fun y _ => ENNReal.ofReal_mul (by positivity)
    _ = _ := by rw [lintegral_sq_exp_neg ha, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- The same moment never exceeds one. -/
theorem isNegativeConditionedBrownianLaw_exp_eval_le_one {ν a : ℝ} (ha : 0 ≤ a)
    {Q : Measure BrownianPath} (hQ : IsNegativeConditionedBrownianLaw ν Q) (t : ℝ≥0) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (a * p t)) ∂Q) ≤ 1 := by
  have : IsProbabilityMeasure Q := hQ.2.1
  calc _ ≤ ∫⁻ _, 1 ∂Q := lintegral_mono_ae <| (isNegativeConditionedBrownianLaw_ae_nonpos hQ).mono fun p hp =>
        ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos ha (hp t)))
    _ = 1 := by simp

/-- At positive drift the moment decays exponentially along integer times, uniformly on a compact
drift range bounded away from zero. -/
theorem isNegativeConditionedBrownianLaw_exp_eval_le_exp {ν₁ ν₂ a : ℝ} (hν₁ : 0 < ν₁)
    (ha : 0 < a) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ ν : ℝ, ν₁ ≤ ν → ν ≤ ν₂ → ∀ Q : Measure BrownianPath,
      IsNegativeConditionedBrownianLaw ν Q → ∀ n : ℕ,
        (∫⁻ p, ENNReal.ofReal (Real.exp (a * p (n : ℝ≥0))) ∂Q) ≤
          ENNReal.ofReal (C * Real.exp (-c * (n : ℝ))) := by
  set K := Real.sqrt (2 / Real.pi)
  set ε := ν₁ ^ 2 / 16
  set ρ := a * ν₁ / 4
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hε0 : 0 < ε := by positivity
  have hρ0 : 0 < ρ := by positivity
  refine ⟨1 + K * (|ν₂| / 2) ^ 3 * (6 / ε ^ 3) + K * (16 / a ^ 3), min ε ρ, by positivity,
    lt_min hε0 hρ0, fun ν hν₁' hν₂' Q hQ n => ?_⟩
  have hν0 : 0 < ν := hν₁.trans_le hν₁'
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine (isNegativeConditionedBrownianLaw_exp_eval_le_one ha.le hQ _).trans ?_
    rw [ENNReal.one_le_ofReal]; simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]; positivity
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have ht0 : (0 : ℝ) < (n : ℝ) := by linarith
    have htpos : (0 : ℝ≥0) < (n : ℝ≥0) := by exact_mod_cast hn
    have hMpos : 0 < ν * (n : ℝ) / 2 := by positivity
    have hT1 : (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
    have hsplit : (∫⁻ p, ENNReal.ofReal (Real.exp (a * p (n : ℝ≥0))) ∂Q) ≤
        ENNReal.ofReal (K * (ν * (n : ℝ) / 2) ^ 3 * Real.exp (-(ν ^ 2 * (n : ℝ) / 8))) +
          ENNReal.ofReal (K * Real.exp (-(a * ν * (n : ℝ) / 4)) * (16 / a ^ 3)) := by
      rw [lintegral_exp_eq_entrance hQ (n : ℝ≥0) htpos, NNReal.coe_natCast,
        ← Ioc_union_Ioi_eq_Ioi hMpos.le, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
      refine add_le_add ?_ ?_
      · calc _ ≤ ∫⁻ _ in Ioc (0 : ℝ) (ν * (n : ℝ) / 2), ENNReal.ofReal
              (K * (ν * (n : ℝ) / 2) ^ 2 * Real.exp (-(ν ^ 2 * (n : ℝ) / 8))) :=
            setLIntegral_mono' measurableSet_Ioc fun y hy => ENNReal.ofReal_le_ofReal <| by
              have h1 : Real.exp (-(a * y)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hy.1])
              have h3 : y ^ 2 ≤ (ν * (n : ℝ) / 2) ^ 2 := pow_le_pow_left₀ hy.1.le hy.2 2
              have h4 : Real.exp (-(y - ν * (n : ℝ)) ^ 2 / (2 * (n : ℝ))) ≤ Real.exp (-(ν ^ 2 * (n : ℝ) / 8)) := by
                refine Real.exp_le_exp.2 ?_
                have hsq : (ν * (n : ℝ) / 2) ^ 2 ≤ (y - ν * (n : ℝ)) ^ 2 := by
                  calc (ν * (n : ℝ) / 2) ^ 2 ≤ (ν * (n : ℝ) - y) ^ 2 :=
                        pow_le_pow_left₀ hMpos.le (by linarith [hy.2]) 2
                    _ = (y - ν * (n : ℝ)) ^ 2 := by ring
                rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]; linarith
              calc Real.exp (-(a * y)) * conditionedPositiveEntranceDensity ν (n : ℝ) y
                  ≤ 1 * (K * (n : ℝ) ^ (-(3 / 2 : ℝ)) * y ^ 2 * Real.exp (-(y - ν * (n : ℝ)) ^ 2 / (2 * (n : ℝ)))) :=
                    mul_le_mul h1 (entranceDensity_le_gaussian hν0.le ht0 hy.1.le)
                      (conditionedPositiveEntranceDensity_nonneg _ _ _) zero_le_one
                _ = K * (n : ℝ) ^ (-(3 / 2 : ℝ)) * y ^ 2 * Real.exp (-(y - ν * (n : ℝ)) ^ 2 / (2 * (n : ℝ))) := one_mul _
                _ ≤ K * 1 * (ν * (n : ℝ) / 2) ^ 2 * Real.exp (-(ν ^ 2 * (n : ℝ) / 8)) := by gcongr
                _ = _ := by ring
          _ = _ := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      · calc _ ≤ ∫⁻ y in Ioi (ν * (n : ℝ) / 2), ENNReal.ofReal
              (K * Real.exp (-(a * ν * (n : ℝ) / 4)) * (y ^ 2 * Real.exp (-((a / 2) * y)))) :=
            setLIntegral_mono' measurableSet_Ioi fun y hy => ENNReal.ofReal_le_ofReal <| by
              have h1 : Real.exp (-(a * y)) ≤ Real.exp (-(a * ν * (n : ℝ) / 4)) * Real.exp (-((a / 2) * y)) := by
                rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith [hy])
              have hD : conditionedPositiveEntranceDensity ν (n : ℝ) y ≤ K * y ^ 2 :=
                (entranceDensity_le_maxwell ν (n : ℝ) y ht0).trans <|
                  (show K * (n : ℝ) ^ (-(3 / 2 : ℝ)) * y ^ 2 ≤ K * 1 * y ^ 2 by gcongr).trans_eq (by ring)
              exact (mul_le_mul h1 hD (conditionedPositiveEntranceDensity_nonneg _ _ _) (by positivity)).trans_eq (by ring)
          _ ≤ ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal
              (K * Real.exp (-(a * ν * (n : ℝ) / 4)) * (y ^ 2 * Real.exp (-((a / 2) * y)))) :=
            lintegral_mono_set (Ioi_subset_Ioi hMpos.le)
          _ = ENNReal.ofReal (K * Real.exp (-(a * ν * (n : ℝ) / 4))) *
              ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ 2 * Real.exp (-((a / 2) * y))) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact setLIntegral_congr_fun measurableSet_Ioi fun y _ => ENNReal.ofReal_mul (by positivity)
          _ = _ := by
            rw [lintegral_sq_exp_neg (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp; ring
    refine hsplit.trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcube : (n : ℝ) ^ 3 * Real.exp (-(2 * ε * (n : ℝ))) ≤ 6 / ε ^ 3 * Real.exp (-(ε * (n : ℝ))) := by
      have h6 := Real.pow_div_factorial_le_exp (ε * (n : ℝ)) (by positivity) 3
      rw [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num [Nat.factorial], div_le_iff₀ (by norm_num)] at h6
      have h7 : (n : ℝ) ^ 3 * Real.exp (-(ε * (n : ℝ))) ≤ 6 / ε ^ 3 := by
        rw [le_div_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_right h6 (Real.exp_nonneg (-(ε * (n : ℝ))))
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at this; linarith
      calc (n : ℝ) ^ 3 * Real.exp (-(2 * ε * (n : ℝ)))
          = ((n : ℝ) ^ 3 * Real.exp (-(ε * (n : ℝ)))) * Real.exp (-(ε * (n : ℝ))) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ 6 / ε ^ 3 * Real.exp (-(ε * (n : ℝ))) := mul_le_mul_of_nonneg_right h7 (Real.exp_nonneg _)
    have ht1 : K * (ν * (n : ℝ) / 2) ^ 3 * Real.exp (-(ν ^ 2 * (n : ℝ) / 8)) ≤
        K * (|ν₂| / 2) ^ 3 * (6 / ε ^ 3) * Real.exp (-(min ε ρ * (n : ℝ))) := by
      have e1 : (ν * (n : ℝ) / 2) ^ 3 ≤ (|ν₂| * (n : ℝ) / 2) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by nlinarith [hν₂'.trans (le_abs_self ν₂)]) 3
      have e2 : Real.exp (-(ν ^ 2 * (n : ℝ) / 8)) ≤ Real.exp (-(2 * ε * (n : ℝ))) :=
        Real.exp_le_exp.2 (by nlinarith [pow_le_pow_left₀ hν₁.le hν₁' 2])
      have e3 : Real.exp (-(ε * (n : ℝ))) ≤ Real.exp (-(min ε ρ * (n : ℝ))) :=
        Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left ε ρ) ht0.le))
      calc K * (ν * (n : ℝ) / 2) ^ 3 * Real.exp (-(ν ^ 2 * (n : ℝ) / 8))
          ≤ K * (|ν₂| * (n : ℝ) / 2) ^ 3 * Real.exp (-(2 * ε * (n : ℝ))) := by gcongr
        _ = K * (|ν₂| / 2) ^ 3 * ((n : ℝ) ^ 3 * Real.exp (-(2 * ε * (n : ℝ)))) := by ring
        _ ≤ K * (|ν₂| / 2) ^ 3 * (6 / ε ^ 3 * Real.exp (-(ε * (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left hcube (by positivity)
        _ ≤ K * (|ν₂| / 2) ^ 3 * (6 / ε ^ 3 * Real.exp (-(min ε ρ * (n : ℝ)))) := by gcongr
        _ = _ := by ring
    have ht2 : K * Real.exp (-(a * ν * (n : ℝ) / 4)) * (16 / a ^ 3) ≤
        K * (16 / a ^ 3) * Real.exp (-(min ε ρ * (n : ℝ))) := by
      have e : Real.exp (-(a * ν * (n : ℝ) / 4)) ≤ Real.exp (-(min ε ρ * (n : ℝ))) :=
        Real.exp_le_exp.2 (by nlinarith [min_le_right ε ρ, mul_le_mul_of_nonneg_left hν₁' ha.le])
      calc _ = K * (16 / a ^ 3) * Real.exp (-(a * ν * (n : ℝ) / 4)) := by ring
        _ ≤ _ := by gcongr
    rw [neg_mul]; nlinarith [ht1, ht2, Real.exp_nonneg (-(min ε ρ * (n : ℝ)))]

/-- After any deterministic time, the unit-window oscillation of a negative conditioned entrance
path has exponential moments of every order, uniformly over bounded drifts. -/
theorem isNegativeConditionedBrownianLaw_unitIncrement_exp_le (θ ν₀ : ℝ) (hθ : 0 ≤ θ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ ν : ℝ, ν ≤ ν₀ → ∀ Q : Measure BrownianPath,
      IsNegativeConditionedBrownianLaw ν Q → ∀ n : ℝ≥0,
        (∫⁻ p, ENNReal.ofReal (Real.exp (θ * brownianUnitNorm (brownianShiftPath n p))) ∂Q) ≤ C := by
  have hm (c : ℝ) (n : ℝ≥0) : Measurable (fun p : BrownianPath =>
      ENNReal.ofReal (Real.exp (c * brownianUnitNorm (brownianShiftPath n p)))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      (continuous_brownianUnitNorm.measurable.comp
        (continuous_brownianShiftPath.measurable.comp (measurable_const.prodMk measurable_id)))))
  refine ⟨ENNReal.ofReal (Real.exp (θ * ν₀)) * (3 * brownianWindowExponentialConstant (3 * θ)),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (by norm_num) (brownianWindowExponentialConstant_lt_top _)),
    fun ν hν Q hQ n => ?_⟩
  rw [negativeConditionedBrownianLaw_eq_wiener ν hQ, lintegral_map (hm θ n) (measurable_negativeRogersPitmanPath ν)]
  have hpt (V : BrownianTriple) :
      ENNReal.ofReal (Real.exp (θ * brownianUnitNorm (brownianShiftPath n (negativeRogersPitmanPath ν V)))) ≤
        ENNReal.ofReal (Real.exp (θ * ν₀)) * ∑ i : Fin 3,
          ENNReal.ofReal (Real.exp (3 * θ * brownianUnitNorm (brownianShiftPath n (V i)))) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnorm : brownianUnitNorm (brownianShiftPath n (negativeRogersPitmanPath ν V)) ≤
        ν + ∑ i : Fin 3, brownianUnitNorm (brownianShiftPath n (V i)) := by
      refine (ContinuousMap.norm_le _ (add_nonneg hQ.1 (Finset.sum_nonneg fun _ _ => norm_nonneg _))).2 fun u => ?_
      rw [Real.norm_eq_abs]
      have habs : |brownianShiftPath n (negativeRogersPitmanPath ν V) u.1| =
          |‖rogersPitmanVectorAt ν V (n + u.1)‖ - ‖rogersPitmanVectorAt ν V n‖| := by
        change |-‖rogersPitmanVectorAt ν V (n + u.1)‖ - -‖rogersPitmanVectorAt ν V n‖| = _
        rw [← abs_neg]; congr 1; ring
      have heuc (x : EuclideanSpace ℝ (Fin 3)) : ‖x‖ ≤ ∑ i, |x i| := by
        rw [EuclideanSpace.norm_eq]
        exact Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, by
          simpa only [Real.norm_eq_abs] using
            Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |x i|) (fun _ _ => abs_nonneg _)⟩
      have hcoord (p : BrownianPath) : |p u.1| ≤ brownianUnitNorm p := by
        simpa [Real.norm_eq_abs] using (p.restrict (Icc 0 (1 : ℝ≥0))).norm_coe_le_norm u
      rw [habs]
      refine (abs_norm_sub_norm_le _ _).trans ((heuc _).trans ?_)
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      have h0 : (rogersPitmanVectorAt ν V (n + u.1) - rogersPitmanVectorAt ν V n) 0 =
          brownianShiftPath n (V 0) u.1 + ν * (u.1 : ℝ) := by simp [rogersPitmanVectorAt, brownianShiftPath]; ring
      have h1 : (rogersPitmanVectorAt ν V (n + u.1) - rogersPitmanVectorAt ν V n) 1 =
          brownianShiftPath n (V 1) u.1 := by simp [rogersPitmanVectorAt, brownianShiftPath]
      have h2 : (rogersPitmanVectorAt ν V (n + u.1) - rogersPitmanVectorAt ν V n) 2 =
          brownianShiftPath n (V 2) u.1 := by simp [rogersPitmanVectorAt, brownianShiftPath]
      rw [h0, h1, h2]
      have ha := abs_add_le (brownianShiftPath n (V 0) u.1) (ν * (u.1 : ℝ))
      rw [abs_of_nonneg (mul_nonneg hQ.1 u.1.coe_nonneg)] at ha
      linarith [hcoord (brownianShiftPath n (V 0)), hcoord (brownianShiftPath n (V 1)),
        hcoord (brownianShiftPath n (V 2)), ha, mul_le_of_le_one_right hQ.1 (show (u.1 : ℝ) ≤ 1 by exact_mod_cast u.2.2)]
    refine (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hnorm hθ)).trans ?_
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have hexp (y : ℝ) : Real.exp (3 * θ * y) = Real.exp (θ * y) ^ 3 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have he : Real.exp (θ * (ν + (brownianUnitNorm (brownianShiftPath n (V 0)) +
        brownianUnitNorm (brownianShiftPath n (V 1)) + brownianUnitNorm (brownianShiftPath n (V 2))))) =
        Real.exp (θ * ν) * (Real.exp (θ * brownianUnitNorm (brownianShiftPath n (V 0))) *
          Real.exp (θ * brownianUnitNorm (brownianShiftPath n (V 1))) *
          Real.exp (θ * brownianUnitNorm (brownianShiftPath n (V 2)))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hexp, hexp, hexp, he]
    set a := Real.exp (θ * brownianUnitNorm (brownianShiftPath n (V 0)))
    set b := Real.exp (θ * brownianUnitNorm (brownianShiftPath n (V 1)))
    set c := Real.exp (θ * brownianUnitNorm (brownianShiftPath n (V 2)))
    have hamgm : a * b * c ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
      nlinarith [mul_nonneg (add_nonneg (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le)
        (add_nonneg (add_nonneg (sq_nonneg (a - b)) (sq_nonneg (b - c))) (sq_nonneg (c - a))),
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le]
    exact mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hν hθ)) hamgm
      (by positivity) (Real.exp_pos _).le
  calc _ ≤ ∫⁻ V, ENNReal.ofReal (Real.exp (θ * ν₀)) * ∑ i : Fin 3,
          ENNReal.ofReal (Real.exp (3 * θ * brownianUnitNorm (brownianShiftPath n (V i)))) ∂wienerTripleMeasure :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp (θ * ν₀)) * ∑ i : Fin 3,
          ∫⁻ V, ENNReal.ofReal (Real.exp (3 * θ * brownianUnitNorm (brownianShiftPath n (V i)))) ∂wienerTripleMeasure := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1; exact lintegral_finsetSum _ fun i _ => (hm (3 * θ) n).comp (measurable_pi_apply i)
    _ ≤ ENNReal.ofReal (Real.exp (θ * ν₀)) * ∑ _i : Fin 3, brownianWindowExponentialConstant (3 * θ) := by
        gcongr with i
        rw [← lintegral_map (hm (3 * θ) n) (measurable_pi_apply i), (wienerTriple_coordinatePath_hasLaw i).map_eq]
        exact brownianUnitIncrement_exponential_moment_le wienerPathMeasure wienerPathMeasure_isBrownian n (3 * θ) (by positivity)
    _ = _ := by simp [Finset.sum_const]

end DOZZ.Proofs
