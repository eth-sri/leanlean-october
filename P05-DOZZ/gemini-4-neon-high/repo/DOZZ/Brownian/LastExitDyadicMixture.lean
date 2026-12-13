/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.LastExitKernelRealProjectionLimit

/-!
# Weighted mixture estimates for the dyadic last-exit cells

The deterministic-time cell formula is a mixture of reference kernels, weighted by the probability
of avoiding the barrier after the cell endpoint. This file supplies the elementary bounds used to
pass that mixture to the entrance kernel.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The avoidance weight is a subprobability weight, and it is positive precisely above the
barrier. -/
theorem lastExitAvoidanceFactor_bounds
    {ν c x : ℝ} (hν : 0 < ν) (hc : 0 < c) :
    0 ≤ lastExitAvoidanceFactor ν c x ∧ lastExitAvoidanceFactor ν c x ≤ 1 := by
  by_cases hcx : c < x
  · simp only [lastExitAvoidanceFactor, ite_eq_left hcx, conditionedH, ite_eq_right hν.ne']
    have hden : 0 < 1 - Real.exp (-2 * ν * x) :=
      sub_pos.2 (Real.exp_lt_one_iff.2 (by nlinarith))
    have hnum : 0 < 1 - Real.exp (-2 * ν * (x - c)) :=
      sub_pos.2 (Real.exp_lt_one_iff.2 (by nlinarith))
    exact ⟨div_nonneg hnum.le hden.le,
      (div_le_one hden).2 (sub_le_sub_left (Real.exp_le_exp.2 (by nlinarith)) 1)⟩
  · simp [lastExitAvoidanceFactor, hcx]

/-- The avoidance weight is measurable as a function of the endpoint state. -/
theorem measurable_lastExitAvoidanceFactor (ν c : ℝ) :
    Measurable (lastExitAvoidanceFactor ν c) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (((measurable_conditionedH_ref ν).comp (measurable_id.sub measurable_const)).div
      (measurable_conditionedH_ref ν)) measurable_const

/-- The finite-dimensional laws of the shifted path at the dyadic ceiling converge to the
entrance finite-dimensional law. The proof is a weighted-mixture estimate: near the barrier the
reference kernel is close to its entrance limit, while the total weight of endpoints away from the
barrier is the endpoint tail proved in `LastExitDyadicEndpointTail`. -/
theorem negativeConditionedDyadicLastExit_finiteProjection_tendsto_entrance
    {ν : ℝ} {P B Q : Measure BrownianPath} [IsFiniteMeasure P] [SFinite B]
    (hP : IsNegativeConditionedBrownianLaw ν P)
    (hB : IsBrownianReal (fun t p => p t) B)
    (hν : 0 < ν) (hQ : IsNegativeConditionedBrownianLaw ν Q)
    (c : ℝ≥0) (hc : 0 < (c : ℝ))
    (ncoord : ℕ) (offsets : Fin ncoord → ℚ)
    (hoff : ∀ i, 0 < (offsets i : ℝ)) (hmono : StrictMono offsets)
    (A : Set (Fin ncoord → ℝ)) (hA : MeasurableSet A) :
    Tendsto
      (fun n => P.real (dyadicPositiveLastExitRationalEvent n (c : ℝ)
        {y | (fun i => y (offsets i)) ∈ A}))
      atTop
      (𝓝 ((volume.withDensity (brownianEntranceFinitePDF ν ncoord
        (brownianFirstHitElapsed ncoord
          (fun i => Real.toNNReal (offsets i))))) A).toReal) := by
  classical
  let := hP.2.1
  let C : Set (ℚ → ℝ) := {y | (fun i => y (offsets i)) ∈ A}
  have hC : MeasurableSet C :=
    hA.preimage (measurable_pi_iff.2 fun i => measurable_pi_apply (offsets i))
  let ts : Fin ncoord → ℝ≥0 := fun i => Real.toNNReal (offsets i)
  let ds : Fin ncoord → ℝ≥0 := brownianFirstHitElapsed ncoord ts
  have hds : ∀ i, 0 < ds i := brownianFirstHitElapsed_pos ncoord ts
    (fun i => Real.toNNReal_pos.2 (hoff i))
    (fun i j hij => by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (hoff i).le, Real.coe_toNNReal _ (hoff j).le]
      exact_mod_cast hmono hij)
  let M : Measure (Fin ncoord → ℝ) := volume.withDensity (brownianEntranceFinitePDF ν ncoord ds)
  let : IsProbabilityMeasure M := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact lintegral_brownianEntranceFinitePDF_one Q ν hν hQ ncoord ds hds⟩
  let q : ℝ := M.real A
  have hq0 : 0 ≤ q := measureReal_nonneg
  have hq1 : q ≤ 1 := (measureReal_mono (subset_univ A)).trans_eq (by simp [M])
  have hrefProb : ∀ {z : ℝ}, 0 < z →
      IsProbabilityMeasure (brownianUpperConditionedReferenceFutureKernel B ν hν z) := fun {z} hz => by
    let := isProbabilityMeasure_brownianBelowConditionedLaw B hB ν z hν hz
    rw [brownianUpperConditionedReferenceFutureKernel_apply_conditioned B ν z hν hz]
    infer_instance
  let cell : ℕ → ℕ → Set BrownianPath := fun m k => dyadicLastExitCellEvent m c Set.univ k
  let hit : ℕ → ℕ → Set BrownianPath := fun m k =>
    conditionedPositiveHistoryHitsOnInterval
      (dyadicLastExitCellStartTime m k) (dyadicLastExitCellEndTime m k) c
  let endpoint : ℕ → ℕ → BrownianPath → ℝ := fun m k p =>
    conditionedPositiveStateAt (dyadicLastExitCellEndTime m k) p
  let weight : ℕ → ℕ → BrownianPath → ℝ := fun m k p =>
    lastExitAvoidanceFactor ν (c : ℝ) (endpoint m k p)
  let K : Set (ℚ → ℝ) → ℝ → ℝ := fun S z =>
    (brownianUpperConditionedReferenceFutureKernel B ν hν z).real S
  let w : ℕ → ℕ → ℝ := fun m k => P.real (cell m k)
  let r : ℕ → ℕ → ℝ := fun m k => ∫ p in hit m k, weight m k p * K C (endpoint m k p - c) ∂P
  have hHitMeas (m k : ℕ) : MeasurableSet (hit m k) :=
    (iSup_le fun s => iSup_le fun _ => (measurable_conditionedPositiveProcessValue s).comap_le) _
      (measurableSet_conditionedPositiveHistoryHitsOnInterval _ _ _)
  have hcellTsum (m : ℕ) : (∑' k, P (cell m k)) = P Set.univ := by
    rw [← measure_iUnion
        (fun _ _ h => pairwiseDisjoint_dyadicLastExitCellEvent m c Set.univ h)
        (fun k => measurableSet_dyadicLastExitCellEvent m c Set.univ MeasurableSet.univ k),
      show (⋃ k, cell m k) = Set.univ by
        rw [iUnion_dyadicLastExitCellEvent]; simp [dyadicPositiveLastExitRationalEvent]]
  have hwSummable (m : ℕ) : Summable (w m) :=
    ENNReal.summable_toReal (hcellTsum m ▸ measure_ne_top P Set.univ)
  have hwTsum (m : ℕ) : ∑' k, w m k = 1 :=
    (ENNReal.tsum_toReal_eq fun k => measure_ne_top P _).symm.trans (by rw [hcellTsum]; simp)
  have hwtMeas (m k : ℕ) : Measurable (weight m k) :=
    (measurable_lastExitAvoidanceFactor ν (c : ℝ)).comp
      (measurable_conditionedPositiveStateAt (dyadicLastExitCellEndTime m k))
  have hwtBd (m k : ℕ) (p : BrownianPath) : 0 ≤ weight m k p ∧ weight m k p ≤ 1 :=
    lastExitAvoidanceFactor_bounds hν hc
  have hwInt (m k : ℕ) : Integrable (weight m k) P :=
    Integrable.of_bound (hwtMeas m k).aestronglyMeasurable 1 <| Eventually.of_forall fun p => by
      have ha := hwtBd m k p; rw [Real.norm_of_nonneg ha.1]; exact ha.2
  have hKInt (S : Set (ℚ → ℝ)) (hS : MeasurableSet S) (m k : ℕ) :
      Integrable (fun p => weight m k p * K S (endpoint m k p - c)) P := by
    have hmK : Measurable (K S) := ENNReal.measurable_toReal.comp
      (Kernel.measurable_coe (brownianUpperConditionedReferenceFutureKernel B ν hν) hS)
    refine Integrable.of_bound
      ((hwtMeas m k).mul (hmK.comp ((measurable_conditionedPositiveStateAt _).sub measurable_const))).aestronglyMeasurable
      1 (Eventually.of_forall fun p => ?_)
    by_cases hx : c < endpoint m k p
    · let := hrefProb (sub_pos.2 hx)
      have h1 : K S (endpoint m k p - c) ≤ 1 := (measureReal_mono (subset_univ S)).trans_eq (by simp)
      have ha := hwtBd m k p
      rw [Real.norm_of_nonneg (mul_nonneg ha.1 measureReal_nonneg)]
      exact (mul_le_mul_of_nonneg_right ha.2 measureReal_nonneg).trans (by linarith)
    · simp [weight, lastExitAvoidanceFactor, endpoint, hx]
  have hwtInt (m k : ℕ) : w m k = ∫ p in hit m k, weight m k p ∂P := by
    have h := negativeConditionedDyadicLastExitCell_test_measure hP hB hν c hc m k Set.univ MeasurableSet.univ
    refine h.trans (setIntegral_congr_fun (hHitMeas m k) fun p _ => ?_)
    by_cases hx : c < endpoint m k p
    · let := hrefProb (sub_pos.2 hx); rw [probReal_univ, mul_one]
    · simp [weight, lastExitAvoidanceFactor, endpoint, hx]
  have hrTsumEq (m : ℕ) : (∑' k, r m k) = P.real (dyadicPositiveLastExitRationalEvent m (c : ℝ) C) :=
    (negativeConditionedDyadicLastExitEvent_measure_eq_tsum hP hB hν c hc m C hC).symm
  have hrSummable (m : ℕ) : Summable (r m) := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (hwSummable m)
    · dsimp only [r, hit, weight, endpoint, K]
      rw [← negativeConditionedDyadicLastExitCell_test_measure hP hB hν c hc m k C hC]
      exact measureReal_nonneg
    · dsimp only [r, hit, weight, endpoint, K]
      rw [← negativeConditionedDyadicLastExitCell_test_measure hP hB hν c hc m k C hC]
      exact measureReal_mono (fun _ hp => ⟨hp.1, trivial⟩) (measure_ne_top P _)
  have hkernelLimit :=
    brownianUpperConditionedReferenceFutureKernel_real_projection_tendsto_entrance
      B hB Q ν hν hQ ncoord offsets hoff hmono A hA
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δ, hδ, hnear⟩ := Metric.mem_nhdsWithin_iff.1
    (hkernelLimit.eventually (Metric.ball_mem_nhds q hε2))
  let D : Set (ℚ → ℝ) := {y | δ ≤ y 0}
  have hD : MeasurableSet D := measurableSet_le measurable_const (measurable_pi_apply 0)
  let tail : ℕ → ℕ → ℝ := fun m k => ∫ p in hit m k, weight m k p * K D (endpoint m k p - c) ∂P
  have htailTsum (m : ℕ) : (∑' k, tail m k) = P.real (dyadicPositiveLastExitRationalEvent m (c : ℝ) D) :=
    (negativeConditionedDyadicLastExitEvent_measure_eq_tsum hP hB hν c hc m D hD).symm
  have htailSummable (m : ℕ) : Summable (tail m) := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (hwSummable m)
    · dsimp only [tail, hit, weight, endpoint, K]
      rw [← negativeConditionedDyadicLastExitCell_test_measure hP hB hν c hc m k D hD]
      exact measureReal_nonneg
    · dsimp only [tail, hit, weight, endpoint, K]
      rw [← negativeConditionedDyadicLastExitCell_test_measure hP hB hν c hc m k D hD]
      exact measureReal_mono (fun _ hp => ⟨hp.1, trivial⟩) (measure_ne_top P _)
  have hlocal (m k : ℕ) : |r m k - q * w m k| ≤ (ε / 2) * w m k + tail m k := by
    rw [show r m k - q * w m k = ∫ p in hit m k, weight m k p * (K C (endpoint m k p - c) - q) ∂P by
      dsimp [r]; rw [hwtInt m k, ← integral_const_mul,
        ← integral_sub (hKInt C hC m k).integrableOn ((hwInt m k).const_mul q).integrableOn]
      exact setIntegral_congr_fun (hHitMeas m k) fun p _ => by ring]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [show (ε / 2) * w m k + tail m k =
        ∫ p in hit m k, (ε / 2) * weight m k p + weight m k p * K D (endpoint m k p - c) ∂P by
      dsimp [tail]; rw [hwtInt m k, ← integral_const_mul,
        ← integral_add ((hwInt m k).const_mul (ε / 2)).integrableOn (hKInt D hD m k).integrableOn]]
    refine setIntegral_mono_on
      (((hKInt C hC m k).sub ((hwInt m k).const_mul q)).congr
        (Eventually.of_forall fun p => by simp only [Pi.sub_apply]; ring)).norm.integrableOn
      (((hwInt m k).const_mul (ε / 2)).add (hKInt D hD m k)).integrableOn (hHitMeas m k) fun p _ => ?_
    have ha := hwtBd m k p
    by_cases hx : c < endpoint m k p
    · set z := endpoint m k p - c
      have hz : 0 < z := sub_pos.2 hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ha.1,
        show K D z = if δ ≤ z then 1 else 0 from
          brownianUpperConditionedReferenceFutureKernel_real_initialIci B hB ν z δ hν hz]
      by_cases hzd : z < δ
      · have hval : |K C z - q| < ε / 2 := by
          simpa [K, C, Real.dist_eq] using hnear ⟨by simpa [Real.dist_eq, abs_of_pos hz] using hzd, hz⟩
        rw [ite_eq_right (not_le_of_gt hzd), mul_zero, add_zero]
        nlinarith [ha.1, hval]
      · let := hrefProb hz
        have hK0 : 0 ≤ K C z := measureReal_nonneg
        have hK1 : K C z ≤ 1 := (measureReal_mono (subset_univ C)).trans_eq (by simp)
        rw [ite_eq_left (le_of_not_gt hzd), mul_one]
        have habs : |K C z - q| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
        nlinarith [ha.1, hε2]
    · simp [weight, lastExitAvoidanceFactor, endpoint, hx]
  have htailEv : ∀ᶠ m in atTop, (∑' k, tail m k) < ε / 2 := by
    have ht := tendsto_measureReal_dyadicPositiveLastExitRationalEvent_zero_eval_ge
      hP hB hν c hc δ hδ
    simpa only [htailTsum] using ht.eventually (Iio_mem_nhds hε2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 htailEv
  refine ⟨N, fun m hm => ?_⟩
  rw [Real.dist_eq, ← hrTsumEq m]
  change |(∑' k, r m k) - q| < ε
  rw [show (∑' k, r m k) - q = ∑' k, (r m k - q * w m k) by
    rw [(hrSummable m).tsum_sub ((hwSummable m).mul_left q), (hwSummable m).tsum_mul_left, hwTsum m, mul_one]]
  have hdom : Summable (fun k => (ε / 2) * w m k + tail m k) :=
    ((hwSummable m).mul_left (ε / 2)).add (htailSummable m)
  have habsSum : Summable (fun k => |r m k - q * w m k|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (hlocal m) hdom
  calc |∑' k, (r m k - q * w m k)|
      = ‖∑' k, (r m k - q * w m k)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k, ‖r m k - q * w m k‖ := norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using habsSum)
    _ = ∑' k, |r m k - q * w m k| := by simp only [Real.norm_eq_abs]
    _ ≤ ∑' k, ((ε / 2) * w m k + tail m k) := habsSum.tsum_le_tsum (hlocal m) hdom
    _ = ε / 2 + ∑' k, tail m k := by
        rw [((hwSummable m).mul_left (ε / 2)).tsum_add (htailSummable m),
          (hwSummable m).tsum_mul_left, hwTsum m, mul_one]
    _ < ε := by linarith [hN m hm]

end DOZZ.Proofs

end
