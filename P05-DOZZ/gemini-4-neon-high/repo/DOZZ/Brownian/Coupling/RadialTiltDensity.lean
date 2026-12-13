/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Coupling.RadialProfiles
public import DOZZ.Brownian.ConditionedKernelShiftedRatio
public import DOZZ.Brownian.ConditionedFDDUniqueness

/-! # Terminal tilt and the literal Doob density -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Topology Classical

namespace DOZZ.Proofs

private theorem rogersPitman_radial_fdd_positive (n : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (times : Fin (n + 1) → ℝ≥0) (hpos : ∀ i, 0 < times i) (hmono : StrictMono times) :
    wienerTripleMeasure.map (fun V i => ‖rogersPitmanVectorAt a V (times i)‖) =
      radialSkeletonDensityMeasure a (fun i => (times i : ℝ)) := by
  have hm : Measurable (fun V : BrownianTriple => fun i => ‖rogersPitmanVectorAt a V (times i)‖) :=
    measurable_pi_iff.mpr fun i => (ContinuousMap.measurable_eval (times i)).comp (measurable_rogersPitmanPath a)
  let _ : IsProbabilityMeasure (wienerTripleMeasure.map (fun V i => ‖rogersPitmanVectorAt a V (times i)‖)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  -- Density tilt induction
  have hnonpos (b : ℝ) (m : ℕ) (ts x : Fin (m + 1) → ℝ) (hx : x (Fin.last m) ≤ 0) :
      conditionedPositiveFDDDensity b (List.ofFn ts) (List.ofFn x) = 0 := by
    cases m with
    | zero =>
      rw [List.ofFn_succ (f := ts), List.ofFn_succ (f := x)]
      simp only [List.ofFn_zero, conditionedPositiveFDDDensity, conditionedPositiveTimeChainDensity,
        mul_one, Fin.last_zero, conditionedPositiveEntranceDensity, not_lt.mpr hx, and_false, ite_false]
    | succ m =>
      rw [conditionedPositiveFDDDensity_last_split b m ts x]
      simp only [conditionedPositiveTransitionDensity, not_lt.mpr hx, and_false, ite_false, mul_zero]
  have htilt : ∀ (m : ℕ) (ts x : Fin (m + 1) → ℝ), (∀ i, 0 < ts i) → StrictMono ts →
      conditionedPositiveFDDDensity a (List.ofFn ts) (List.ofFn x) =
        conditionedPositiveFDDDensity 0 (List.ofFn ts) (List.ofFn x) *
          (Real.exp (-a ^ 2 * ts (Fin.last m) / 2) * radialAngularFactor a (x (Fin.last m))) := by
    intro m; induction m with
    | zero =>
      intro ts x hp _
      rw [List.ofFn_succ (f := ts), List.ofFn_succ (f := x)]
      simp only [List.ofFn_zero, conditionedPositiveFDDDensity, conditionedPositiveTimeChainDensity, mul_one, Fin.last_zero]
      by_cases h0 : a = 0
      · subst a; simp [radialAngularFactor_zero]
      · by_cases hr : 0 < x 0
        · rw [entranceDensity_eq_radialGaussian (lt_of_le_of_ne ha (Ne.symm h0)) (hp 0) hr,
            entranceDensity_zero_eq_radialGaussian (hp 0) hr, radialAngularFactor_of_ne_zero a (x 0) h0 hr.ne',
            show -(x 0) ^ 2 / (2 * ts 0) - a ^ 2 * ts 0 / 2 = -(x 0) ^ 2 / (2 * ts 0) + (-a ^ 2 * ts 0 / 2) by ring, Real.exp_add]
          field_simp
        · simp [conditionedPositiveEntranceDensity, ha, hp 0, hr]
    | succ m ih =>
      intro ts x hp hmo
      have ht := sub_pos.mpr (hmo (Fin.castSucc_lt_last (Fin.last m)))
      rw [conditionedPositiveFDDDensity_last_split a m ts x, conditionedPositiveFDDDensity_last_split 0 m ts x]
      by_cases hx : 0 < x (Fin.last m).castSucc
      · have htr : conditionedPositiveTransitionDensity a (ts (Fin.last (m + 1)) - ts (Fin.last m).castSucc)
            (x (Fin.last m).castSucc) (x (Fin.last (m + 1))) =
            conditionedPositiveTransitionDensity 0 (ts (Fin.last (m + 1)) - ts (Fin.last m).castSucc)
              (x (Fin.last m).castSucc) (x (Fin.last (m + 1))) *
              Real.exp (-a ^ 2 * (ts (Fin.last (m + 1)) - ts (Fin.last m).castSucc) / 2) *
              radialAngularFactor a (x (Fin.last (m + 1))) / radialAngularFactor a (x (Fin.last m).castSucc) := by
          by_cases h0 : a = 0
          · subst a; simp [radialAngularFactor_zero]
          · by_cases hy : 0 < x (Fin.last (m + 1))
            · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm h0)
              have hsx := (Real.sinh_pos_iff.mpr (mul_pos hap hx)).ne'
              have hroot : Real.sqrt (2 * Real.pi * (ts (Fin.last (m + 1)) - ts (Fin.last m).castSucc)) ≠ 0 := by positivity
              rw [conditionedPositiveTransitionDensity_eq_sinh_gaussian_factor hap ht hx hy,
                conditionedPositiveTransitionDensity_zero_eq_sinh_gaussian_factor ht hx hy,
                radialAngularFactor_of_ne_zero a _ h0 hx.ne', radialAngularFactor_of_ne_zero a _ h0 hy.ne',
                show -a ^ 2 * (ts (Fin.last (m + 1)) - ts (Fin.last m).castSucc) / 2 - (x (Fin.last m).castSucc) ^ 2 / (2 * (ts (Fin.last (m + 1)) - ts (Fin.last m).castSucc)) =
                  (-a ^ 2 * (ts (Fin.last (m + 1)) - ts (Fin.last m).castSucc) / 2) + (-(x (Fin.last m).castSucc) ^ 2 / (2 * (ts (Fin.last (m + 1)) - ts (Fin.last m).castSucc))) by ring,
                Real.exp_add, show x (Fin.last m).castSucc / (ts (Fin.last (m + 1)) - ts (Fin.last m).castSucc) * x (Fin.last (m + 1)) =
                  x (Fin.last m).castSucc * x (Fin.last (m + 1)) / (ts (Fin.last (m + 1)) - ts (Fin.last m).castSucc) by ring]
              field_simp [hroot, hsx, h0, hx.ne', hy.ne']
            · simp [conditionedPositiveTransitionDensity, ha, ht, hx, hy]
        have hang_pos : 0 < radialAngularFactor a (x (Fin.last m).castSucc) := by
          by_cases h0 : a = 0
          · rw [h0, radialAngularFactor_zero]; exact zero_lt_one
          · rw [radialAngularFactor_of_ne_zero a _ h0 hx.ne']
            exact div_pos (Real.sinh_pos_iff.mpr (mul_pos (lt_of_le_of_ne ha (Ne.symm h0)) hx))
              (mul_pos (lt_of_le_of_ne ha (Ne.symm h0)) hx)
        have hpast := ih (Fin.init ts) (Fin.init x) (fun i => hp i.castSucc) (hmo.comp Fin.strictMono_castSucc)
        dsimp only [Fin.init] at hpast
        rw [htr, hpast]
        have hexp : Real.exp (-a ^ 2 * ts (Fin.last m).castSucc / 2) *
            Real.exp (-a ^ 2 * (ts (Fin.last (m + 1)) - ts (Fin.last m).castSucc) / 2) =
            Real.exp (-a ^ 2 * ts (Fin.last (m + 1)) / 2) := by rw [← Real.exp_add]; congr 1; ring
        field_simp [hang_pos.ne']
        have heq := congrArg (fun r : ℝ =>
          conditionedPositiveFDDDensity 0 (List.ofFn (Fin.init ts)) (List.ofFn (Fin.init x)) *
            conditionedPositiveTransitionDensity 0 (ts (Fin.last (m + 1)) - ts (Fin.last m).castSucc)
              (x (Fin.last m).castSucc) (x (Fin.last (m + 1))) *
            radialAngularFactor a (x (Fin.last (m + 1))) * r) hexp
        convert heq using 1 <;> ring_nf
      · rw [hnonpos a m (Fin.init ts) (Fin.init x) (le_of_not_gt hx),
          hnonpos 0 m (Fin.init ts) (Fin.init x) (le_of_not_gt hx), zero_mul, zero_mul, zero_mul]
  -- Measure equality via product tests
  have hprod_eq (f : Fin (n + 1) → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
      (∫⁻ x, ∏ i, f i (x i) ∂wienerTripleMeasure.map (fun V i => ‖rogersPitmanVectorAt a V (times i)‖)) =
        ∫⁻ x, ∏ i, f i (x i) ∂radialSkeletonDensityMeasure a (fun i => (times i : ℝ)) := by
    have hprod : Measurable (fun x : Fin (n + 1) → ℝ => ∏ i, f i (x i)) :=
      Finset.measurable_prod Finset.univ fun i _ => (hf i).comp (measurable_pi_apply i)
    rw [lintegral_map hprod hm, rogersPitman_radial_product_terminal_likelihood n a times f hpos hmono hf]
    have htest : Measurable (fun x : Fin (n + 1) → ℝ => (∏ i, f i (x i)) *
        radialTerminalLikelihood a (times (Fin.last n)) (x (Fin.last n))) :=
      hprod.mul ((measurable_radialTerminalLikelihood a _).comp (measurable_pi_apply _))
    change (∫⁻ V, (fun x : Fin (n + 1) → ℝ => (∏ i, f i (x i)) *
      radialTerminalLikelihood a (times (Fin.last n)) (x (Fin.last n))) (wienerRadialSamples times V) ∂wienerTripleMeasure) = _
    rw [lintegral_wienerRadialSamples_zeroDrift n times hpos hmono _ htest, radialSkeletonDensityMeasure,
      lintegral_withDensity_eq_lintegral_mul volume (measurable_conditionedPositiveFDDVectorDensity a _) hprod]
    refine lintegral_congr fun x => ?_
    dsimp only [Pi.mul_apply]
    have hna := conditionedPositiveFDDDensity_nonneg ha (List.ofFn fun i => (times i : ℝ)) (List.ofFn x) (by simp)
    have hn0 := conditionedPositiveFDDDensity_nonneg le_rfl (List.ofFn fun i => (times i : ℝ)) (List.ofFn x) (by simp)
    have hd : conditionedPositiveFDDVectorDensity a (fun i => (times i : ℝ)) x =
        conditionedPositiveFDDVectorDensity 0 (fun i => (times i : ℝ)) x *
          radialTerminalLikelihood a (times (Fin.last n)) (x (Fin.last n)) := by
      simp only [conditionedPositiveFDDVectorDensity, max_eq_right hna, max_eq_right hn0]
      rw [htilt n (fun i => (times i : ℝ)) x (fun i => hpos i) (fun _ _ h => hmono h), ENNReal.ofReal_mul hn0]
      by_cases hx : 0 < x (Fin.last n)
      · rw [ENNReal.ofReal_mul (Real.exp_pos _).le]; rfl
      · rw [hnonpos 0 n (fun i => (times i : ℝ)) x (le_of_not_gt hx), ENNReal.ofReal_zero, zero_mul]
    rw [hd]; ac_rfl
  let C := fun _ : Fin (n + 1) => {S : Set ℝ | MeasurableSet S}
  have hgen : (inferInstance : MeasurableSpace (Fin (n + 1) → ℝ)) =
      MeasurableSpace.generateFrom (univ.pi '' univ.pi C) :=
    (generateFrom_eq_pi (fun _ => MeasurableSpace.generateFrom_measurableSet)
      fun _ => ⟨fun _ => univ, fun _ => MeasurableSet.univ, by ext x; simp⟩).symm
  have huniv := hprod_eq (fun _ _ => 1) (fun _ => measurable_const)
  simp only [Finset.prod_const_one, lintegral_one] at huniv
  refine ext_of_generate_finite _ hgen (IsPiSystem.pi fun _ => MeasurableSpace.isPiSystem_measurableSet) ?_ huniv
  rintro S ⟨s, hs, rfl⟩
  have hms : ∀ i, MeasurableSet (s i) := mem_univ_pi.mp hs
  have htest := hprod_eq (fun i => (s i).indicator (fun _ => 1)) (fun i => measurable_const.indicator (hms i))
  have hind (x : Fin (n + 1) → ℝ) : (∏ i, (s i).indicator (fun _ => (1 : ℝ≥0∞)) (x i)) =
      (univ.pi s).indicator (fun _ => 1) x := by
    by_cases hx : ∀ i, x i ∈ s i
    · rw [indicator_of_mem (mem_univ_pi.mpr hx)]; simp only [indicator_of_mem (hx _), Finset.prod_const_one]
    · rw [indicator_of_notMem (fun hx' => hx (mem_univ_pi.mp hx'))]
      obtain ⟨i, hi⟩ := not_forall.mp hx
      exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)
  simp_rw [hind] at htest
  simpa only [lintegral_indicator (MeasurableSet.pi (to_countable _) fun i _ => hms i), setLIntegral_one] using htest

/-- The whole positive Rogers--Pitman path law has every exact finite-dimensional density. -/
theorem rogersPitmanWienerMeasure_fdd (n : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (times : Fin (n + 1) → ℝ≥0) (hpos : ∀ i, 0 < times i) (hmono : StrictMono times) :
    (rogersPitmanWienerMeasure a).map (fun p i => p (times i)) =
      radialSkeletonDensityMeasure a (fun i => (times i : ℝ)) := by
  rw [rogersPitmanWienerMeasure, rogersPitmanEntranceMeasure,
    Measure.map_map (measurable_pi_iff.mpr fun i => ContinuousMap.measurable_eval _) (measurable_rogersPitmanPath a)]
  exact rogersPitman_radial_fdd_positive n a ha times hpos hmono

/-- Unconditional realization of the full negative conditioned law at every nonnegative drift. -/
theorem negativeRogersPitmanWienerMeasure_isConditioned (a : ℝ) (ha : 0 ≤ a) :
    IsNegativeConditionedBrownianLaw a (negativeRogersPitmanWienerMeasure a) := by
  refine ⟨ha, inferInstance, negativeRogersPitmanWienerMeasure_zero_ae a, fun n hn times hpos hmono => ?_⟩
  cases n with
  | zero => omega
  | succ n =>
    rw [negativeRogersPitmanWienerMeasure, negativeRogersPitmanEntranceMeasure,
      Measure.map_map (measurable_pi_iff.mpr fun i => ContinuousMap.measurable_eval _) (measurable_negativeRogersPitmanPath a)]
    have hm : Measurable (fun V : BrownianTriple => fun i => ‖rogersPitmanVectorAt a V (times i)‖) :=
      measurable_pi_iff.mpr fun i => (ContinuousMap.measurable_eval (times i)).comp (measurable_rogersPitmanPath a)
    have h := congrArg (fun μ : Measure (Fin (n + 1) → ℝ) => μ.map (conditionedCoordinateNegEquiv (Fin (n + 1))))
      (rogersPitman_radial_fdd_positive n a ha times hpos hmono)
    rwa [Measure.map_map (conditionedCoordinateNegEquiv (Fin (n + 1))).measurable hm, radialSkeletonDensityMeasure_map_neg] at h

/-- Every conditioned entrance law agrees with the concrete unconditional Wiener realization. -/
theorem negativeConditionedBrownianLaw_eq_wiener (a : ℝ) {Q : Measure BrownianPath}
    (hQ : IsNegativeConditionedBrownianLaw a Q) : Q = negativeRogersPitmanWienerMeasure a :=
  isNegativeConditionedBrownianLaw_eq a hQ (negativeRogersPitmanWienerMeasure_isConditioned a hQ.1)

/-- Entrance existence at every nonnegative drift, including zero. -/
theorem negativeConditionedBrownianLaw_exists (ν : ℝ) (hν : 0 ≤ ν) :
    ∃! P : Measure BrownianPath, IsNegativeConditionedBrownianLaw ν P :=
  existsUnique_negativeConditionedBrownianLaw_of_exists ν
    ⟨negativeRogersPitmanWienerMeasure ν, negativeRogersPitmanWienerMeasure_isConditioned ν hν⟩

end DOZZ.Proofs
