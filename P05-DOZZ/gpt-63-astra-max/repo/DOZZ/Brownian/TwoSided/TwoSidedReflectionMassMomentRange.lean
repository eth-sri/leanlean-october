/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.LateralUnitBlock.LateralMoment
public import DOZZ.Brownian.Reflection.RtheorAnalytic
public import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency

public section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set TopologicalSpace Topology
open scoped Distributions _root_.ENNReal _root_.NNReal

/-! Charge-uniform reference moments, independent of the chosen source witnesses. -/

/-- On the reference chart, convex moments increase with the charge even when the two
circle-average fields are different versions of the equator field. -/
theorem twosided_reference_cutoff_convex_comparison
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → Distr) (hX : IsEquatorGFF P X) (hY : IsEquatorGFF P Y)
    (Xc Yc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (hYc : IsCircleAverage P Y Yc) (γ g r p : ℝ)
    (hγ : 0 < γ) (hγg : γ ≤ g) (hr : 1 ≤ r) (hp : p ≤ 0 ∨ 1 ≤ p) :
    gmcMassMoment P (regularizedGMC P Xc γ r) (Metric.ball 0 (1 / 8)) p ≤
      gmcMassMoment P (regularizedGMC P Yc g r) (Metric.ball 0 (1 / 8)) p := by
  have hg : 0 < g := lt_of_lt_of_le hγ hγg
  let c : ℝ := γ / g
  have hc0 : 0 ≤ c := div_nonneg hγ.le hg.le
  have hc1 := (div_le_one hg).mpr hγg
  have hc2 : c ^ 2 ≤ 1 := by nlinarith
  let A : Set ℂ := Metric.ball 0 (1 / 8)
  let ν : Measure ℂ := gmcReferenceMeasure.restrict A
  have hA : MeasurableSet A := Metric.isOpen_ball.measurableSet
  have hνfin : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr
    (ne_top_of_le_ne_top gmcReferenceMeasure_univ_ne_top (measure_mono (subset_univ A)))
  have hΦ := circleAverage_smul_isCenteredGaussianField P X hX Xc hXc r c
  have hΨ := circleAverage_isCenteredGaussianField P Y hY Yc hYc r
  have hcov : ∀ᵐ xy ∂ν.prod ν,
      ∫ ω, c * Xc ω xy.1 r * (c * Xc ω xy.2 r) ∂P ≤
        ∫ ω, Yc ω xy.1 r * Yc ω xy.2 r ∂P := by
    rw [show ν.prod ν = (gmcReferenceMeasure.prod gmcReferenceMeasure).restrict (A ×ˢ A) by
      have : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
      rw [Measure.prod_restrict]]
    filter_upwards [ae_restrict_mem (hA.prod hA)] with xy hxy
    conv_lhs => rhs; equals fun ω => c ^ 2 * (Xc ω xy.1 r * Xc ω xy.2 r) => funext ω; ring
    rw [integral_const_mul]
    have h0 := circleField_covariance_nonneg_reference P X hX Xc hXc r hr
      xy.1 hxy.1 xy.2 hxy.2
    have heq : (∫ ω, Yc ω xy.1 r * Yc ω xy.2 r ∂P) =
        ∫ ω, Xc ω xy.1 r * Xc ω xy.2 r ∂P := by
      rw [circleField_covariance_eq P Y hY Yc hYc,
        circleField_covariance_eq P X hX Xc hXc]
    rw [heq]
    nlinarith
  have hdiag : ∀ᵐ x ∂ν, ∫ ω, (c * Xc ω x r) ^ 2 ∂P ≤ ∫ ω, Yc ω x r ^ 2 ∂P := by
    filter_upwards [] with x
    conv_lhs => rhs; ext ω; ring
    rw [integral_const_mul]
    conv_rhs => equals ∫ ω, Xc ω x r ^ 2 ∂P =>
      simp [pow_two, circleField_covariance_eq P Y hY Yc hYc,
        circleField_covariance_eq P X hX Xc hXc]
    have h0 : 0 ≤ ∫ ω, Xc ω x r ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
    nlinarith
  change (∫⁻ ω, regularizedGMC P Xc γ r ω A ^ p ∂P) ≤
    ∫⁻ ω, regularizedGMC P Yc g r ω A ^ p ∂P
  simp only [regularizedGMC_apply_eq_fieldChaosMass_scaled P X hX Xc hXc γ g r hg.ne' A hA,
    regularizedGMC_apply_eq_fieldChaosMass P Y hY Yc hYc g r A hA]
  exact kahane_field_power_convex P P (fun ω x => c * Xc ω x r)
    (fun ω x => Yc ω x r) hΦ hΨ ν (fun _ => 1) measurable_const
    ⟨1, fun _ => le_rfl⟩ g p hp hcov hdiag

/-- Fatou only needs the cutoff estimate after time one; no coarse-cutoff premise is added. -/
theorem twosided_reference_moment_le_of_fine_cutoffs
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (p : ℝ) (C : ℝ≥0∞)
    (hbound : ∀ r : ℝ, 1 ≤ r →
      gmcMassMoment P (regularizedGMC P Xc γ r) (Metric.ball 0 (1 / 8)) p ≤ C) :
    gmcMassMoment P M (Metric.ball 0 (1 / 8)) p ≤ C := by
  let A : Set ℂ := Metric.ball 0 (1 / 8)
  let f : ℕ → Ω → ℝ := fun n ω => (regularizedGMC P Xc γ (n + 1 : ℕ) ω A).toReal
  let g : Ω → ℝ := fun ω => (M ω A).toReal
  have hseq := tendsto_add_atTop_nat 1
  have hfmeas (n : ℕ) : Measurable (f n) :=
    measurable_regularizedGMC_apply_toReal P X hX Xc hXc γ _ A Metric.isOpen_ball.measurableSet
  have hpow (n : ℕ) : AEMeasurable
      (fun ω => ENNReal.rpow (ENNReal.ofReal (max (f n ω) 0)) p) P :=
    (ENNReal.continuous_rpow_const.measurable.comp
      (ENNReal.measurable_ofReal.comp ((hfmeas n).max measurable_const))).aemeasurable
  have hfbound (n : ℕ) : (∫⁻ ω, ENNReal.rpow (ENNReal.ofReal (max (f n ω) 0)) p ∂P) ≤ C := by
    refine le_trans (le_of_eq ?_) (hbound (n + 1 : ℕ) (by norm_num))
    apply lintegral_congr_ae
    filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ (n + 1 : ℕ)] with ω hω
    let _ := hω
    rw [max_eq_left ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine le_trans (le_of_eq ?_) (lintegral_ennreal_rpow_le_of_tendstoInMeasure P f g p C ((regularizedGMC_mass_toReal_tendstoInMeasure P X hX γ hγ hγ2 M hM Xc hXc A
    Metric.isOpen_ball.measurableSet (1 / 8) Metric.ball_subset_closedBall).comp hseq) hpow
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hfbound)
  apply lintegral_congr
  intro ω
  let _ := hM.1 ω
  exact congrArg (· ^ p) (ENNReal.ofReal_toReal (measure_ne_top _ A)).symm

/-- One fixed equator witness at the maximal charge bounds every source witness and every
smaller charge, at any single convex subcritical order. -/
theorem twosided_reference_convex_moments_uniform
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → Distr) (hY : IsEquatorGFF P Y)
    (Yc : Ω → ℂ → ℝ → ℝ) (hYc : IsCircleAverage P Y Yc)
    (g : ℝ) (hg : 0 < g) (hg2 : g < 2) (p : ℝ)
    (hp : p < 0 ∨ 1 ≤ p) (hcrit : p < 4 / g ^ 2) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ g →
      ∀ X : Ω → Distr, ∀ M : Ω → Measure ℂ,
        IsEquatorGFF P X → IsGMCOf P X γ M →
          gmcMassMoment P M (Metric.ball 0 (1 / 8)) p ≤ C := by
  have hfixed : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ r : ℝ, 0 ≤ r →
      gmcMassMoment P (regularizedGMC P Yc g r) (Metric.ball 0 (1 / 8)) p ≤ C := by
    rcases hp with hp | hp
    · obtain ⟨K, hK⟩ := regularizedGMC_reference_inverse_moment_uniform P Y hY Yc hYc
        g hg hg2 (-p) (neg_pos.mpr hp)
      refine ⟨ENNReal.ofReal K, ENNReal.ofReal_lt_top, ?_⟩
      intro r hr
      unfold DOZZ.gmcMassMoment
      simpa using hK r hr
    · exact regularizedGMC_reference_moment_uniform_nonnegative P Y hY Yc hYc g p hg
        (le_trans zero_le_one hp) hcrit (by norm_num) le_rfl
  obtain ⟨C, hC, hbound⟩ := hfixed
  refine ⟨C, hC, ?_⟩
  intro γ hγ hγg X M hX hM
  obtain ⟨Xc, hXc, -⟩ := hM.2
  apply twosided_reference_moment_le_of_fine_cutoffs P X hX γ hγ (lt_of_le_of_lt hγg hg2)
    M hM Xc hXc p C
  intro r hr
  exact (twosided_reference_cutoff_convex_comparison P X Y hX hY Xc Yc hXc hYc γ g r p
    hγ hγg hr (hp.imp le_of_lt id)).trans (hbound r (le_trans zero_le_one hr))

/-! Uniform positive and inverse moments of the given lateral unit masses. -/

/-- A uniform reference inverse moment supplies a uniform annulus inverse moment by retaining
the same-radius disk inside the unit annulus. -/
theorem twosided_source_annulus_inverse_le_reference
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (γ p : ℝ) (M : Ω → Measure ℂ) (Z : Ω → Measure ℝ)
    (hS : IsSourceLateralProjection P X γ M Z) (hγ : 0 < γ) (hγ2 : γ < 2) (hp : p ≤ 0) :
    (∫⁻ ω, (M ω (lateralLogAnnulus 0 1)) ^ p ∂P) ≤
      gmcMassMoment P M (Metric.ball 0 (1 / 8)) p := by
  have he := gmc_local_ball_moment_center_eq P X hS.1 γ hγ hγ2 M hS.2.1
    ((3 / 4 : ℝ) : ℂ) 0 (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num : (0 : ℝ) < 1 / 8) le_rfl (by norm_num) (by
      norm_num) (by norm_num) p
  rw [← he]
  apply lintegral_mono
  intro ω
  exact ennreal_rpow_antitone_of_nonpos
    (measure_mono lateralUnitBlock_retained_disk_subset_annulus) hp

/-- Charge-uniform reference inverse bounds transfer to each actual lateral witness. -/
theorem twosided_lateral_unit_inverse_uniform
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Kγ : Set ℝ)
    (Z : ℝ → Ω → Measure ℝ) (hZ : ∀ γ ∈ Kγ, IsLateralGMCOf P γ (Z γ))
    (p : ℝ) (hp : p < 0) (C : ℝ≥0∞) (hC : C < ⊤)
    (hRef : ∀ γ ∈ Kγ, ∀ X M, IsEquatorGFF P X → IsGMCOf P X γ M →
      gmcMassMoment P M (Metric.ball 0 (1 / 8)) p ≤ C) :
    ∃ C' : ℝ≥0∞, C' < ⊤ ∧ ∀ γ ∈ Kγ,
      (∫⁻ ω, Z γ ω (Ioc 0 1) ^ p ∂P) ≤ C' := by
  obtain ⟨C', hC', hb⟩ := lateralGMC_uniform_interval_moments_of_all_source_annular
    P Kγ _ isCompact_singleton Z hZ 0 1 C hC (by
      intro γ hγ q hq X M hS
      subst q
      exact (twosided_source_annulus_inverse_le_reference P X γ p M (Z γ) hS
        (hZ γ hγ).1 (hZ γ hγ).2.1 hp.le).trans (hRef γ hγ X M hS.1 hS.2.1))
  refine ⟨C', hC', ?_⟩
  intro γ hγ
  simpa using hb γ hγ p (mem_singleton p) 0

/-- Moving the unit interval into the reference chart allows positive moments to transfer
from one uniform reference bound, without assuming charge regularity of the given family. -/
theorem twosided_lateral_unit_positive_uniform
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Kγ : Set ℝ)
    (Z : ℝ → Ω → Measure ℝ) (hZ : ∀ γ ∈ Kγ, IsLateralGMCOf P γ (Z γ))
    (p : ℝ) (hp : 0 ≤ p) (C : ℝ≥0∞) (hC : C < ⊤)
    (hRef : ∀ γ ∈ Kγ, ∀ X M, IsEquatorGFF P X → IsGMCOf P X γ M →
      gmcMassMoment P M (Metric.ball 0 (1 / 8)) p ≤ C) :
    ∃ C' : ℝ≥0∞, C' < ⊤ ∧ ∀ γ ∈ Kγ,
      (∫⁻ ω, Z γ ω (Ioc 0 1) ^ p ∂P) ≤ C' := by
  obtain ⟨C', hC', hb⟩ := lateralGMC_uniform_interval_moments_of_all_source_annular
    P Kγ {p} isCompact_singleton Z hZ (Real.log 8) (1 + Real.log 8) C hC (by
      intro γ hγ q hq X M hS
      subst q
      apply le_trans _ (hRef γ hγ X M hS.1 hS.2.1)
      exact lintegral_mono fun ω => ENNReal.rpow_le_rpow (measure_mono (by
        simpa using lateral_shifted_annulus_subset_reference_ball 0 1)) hp)
  refine ⟨C', hC', ?_⟩
  intro γ hγ
  simpa only [add_neg_cancel, add_neg_cancel_right] using hb γ hγ p (mem_singleton p)
    (-Real.log 8)

/-! Uniform Brownian block envelopes and positive reflection moments across charge ranges. -/

/-- The negative endpoint uses the smallest charge, while the unit oscillation uses the
largest charge. Hölder then gives one geometric envelope for the entire charge range. -/
theorem twosided_conditioned_block_envelope_uniform
    (θ₀ Θ ν₀ N : ℝ) (hθ₀ : 0 < θ₀) (hν₀ : 0 < ν₀) :
    ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ θ : ℝ, θ₀ ≤ θ → θ ≤ Θ → ∀ ν : ℝ, ν₀ ≤ ν → ν ≤ N →
        ∀ Q : Measure BrownianPath, IsNegativeConditionedBrownianLaw ν Q → ∀ n : ℕ,
          (∫⁻ p, positiveBlockEnvelope θ n p ∂Q) ≤
            ENNReal.ofReal (K * Real.exp (-c * n)) ^ (1 / (5 / 4 : ℝ)) *
              C ^ (((5 / 4 : ℝ) - 1) / (5 / 4)) := by
  let r : ℝ := 5 / 4
  have hr : 1 < r := by norm_num
  have hr0 : 0 < r := by positivity
  obtain ⟨K, c, hK, hc, hEval⟩ := isNegativeConditionedBrownianLaw_exp_eval_le_exp
    (ν₂ := N) hν₀ (mul_pos hr0 hθ₀)
  obtain ⟨C, hC, hOsc⟩ := isNegativeConditionedBrownianLaw_unitIncrement_exp_le
    (r / (r - 1) * max Θ 0) N (by positivity)
  refine ⟨K, c, hK, hc, C, hC, ?_⟩
  intro θ hθ₀θ hθΘ ν hν₀ν hνN Q hQ n
  exact (positiveBlockEnvelope_lintegral_le Q θ r (lt_of_lt_of_le hθ₀ hθ₀θ).le hr n).trans
    (mul_le_mul' (ENNReal.rpow_le_rpow (by
      apply le_trans _ (hEval ν hν₀ν hνN Q hQ n)
      apply lintegral_mono_ae
      filter_upwards [isNegativeConditionedBrownianLaw_ae_nonpos hQ] with p hp
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hθ₀θ hr0.le) (hp n)) (one_div_nonneg.mpr hr0.le))
      (ENNReal.rpow_le_rpow (by
        apply le_trans _ (hOsc ν hνN Q hQ n)
        apply lintegral_mono
        intro p
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left (hθΘ.trans (le_max_left _ _))
          (div_nonneg hr0.le (sub_pos.mpr hr).le)) (div_nonneg (sub_pos.mpr hr).le hr0.le)))

/-- One lateral unit moment and uniform positive parameter bounds give a common full
two-sided moment. The same lateral measure is used on both halves. -/
theorem twosided_positive_moment_uniform_from_lateral
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Kγ Kν : Set ℝ)
    (B : ℝ → Ω → BrownianPath × BrownianPath) (Z : ℝ → Ω → Measure ℝ)
    (hData : ∀ γ ∈ Kγ, ∀ ν ∈ Kν,
      IsTwoSidedConditionedBrownianProcess P (B ν) ν ∧
        IsLateralGMCOf P γ (Z γ) ∧ IndepFun (B ν) (Z γ) P)
    (q γ₀ G ν₀ N : ℝ) (hq : 0 < q) (hγ₀ : 0 < γ₀) (hν₀ : 0 < ν₀)
    (hγbound : ∀ γ ∈ Kγ, γ₀ ≤ γ ∧ γ ≤ G)
    (hνbound : ∀ ν ∈ Kν, ν₀ ≤ ν ∧ ν ≤ N)
    (L : ℝ≥0∞) (hL : L < ⊤)
    (hUnit : ∀ γ ∈ Kγ, (∫⁻ ω, Z γ ω (Ioc 0 1) ^ q ∂P) ≤ L) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Kγ, ∀ ν ∈ Kν,
      (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ (B ν) (Z γ) ω) q ∂P) ≤ C := by
  let r : ℝ := 5 / 4
  have hr0 : 0 < r := by positivity
  have he : 0 ≤ (r - 1) / r := by positivity
  obtain ⟨K, c, hK, hc, C, hC, hEnvelope⟩ := twosided_conditioned_block_envelope_uniform
    (q * γ₀) (q * G) ν₀ N (mul_pos hq hγ₀) hν₀
  let g : ℕ → ℝ≥0∞ := fun n =>
    ENNReal.ofReal (K * Real.exp (-c * n)) ^ (1 / r) * C ^ ((r - 1) / r)
  have hSum : halfLineBlockBound q L g < ⊤ := by
    refine halfLineBlockBound_lt_top hq hL (fun _ => ?_) (fun _ => ?_)
    · exact ennreal_tsum_exp_envelope_lt_top K c hK hc C hC hr0 he
    · simp_rw [g, exp_envelope_rpow_eq K c r ((r - 1) / r) q C hr0 hq]
      exact ennreal_tsum_exp_envelope_lt_top K c hK hc C hC (mul_pos hr0 hq)
        (div_nonneg he hq.le)
  refine ⟨3 ^ q * (halfLineBlockBound q L g + halfLineBlockBound q L g),
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq.le (by norm_num))
      (ENNReal.add_lt_top.mpr ⟨hSum, hSum⟩), ?_⟩
  intro γ hγ ν hν
  obtain ⟨hB, hZ, hi⟩ := hData γ hγ ν hν
  apply twoSidedReflectionMass_rpow_lintegral_le_blockBound P γ q (lt_of_lt_of_le hγ₀ (hγbound γ hγ).1).le hq _ _
    (aemeasurable_of_twoSidedConditioned hB) hZ.2.2.2.1 hZ.2.2.2.2.1
    (lateralGMC_singleton_ae P γ _ hZ 0) hi L
    (fun a => (lateralGMC_Icc_unit_moment_le P γ q _ hZ a).trans (hUnit γ hγ)) g
  · intro n
    exact lintegral_positiveBlockEnvelope_comp P _ _ _ hB.1.1 ▸ hEnvelope _ (mul_le_mul_of_nonneg_left (hγbound γ hγ).1 hq.le)
      (mul_le_mul_of_nonneg_left (hγbound γ hγ).2 hq.le) ν
      (hνbound ν hν).1 (hνbound ν hν).2 _ hB.1.2 n
  · intro n
    exact lintegral_positiveBlockEnvelope_comp P _ _ _ hB.2.1.1 ▸ hEnvelope _ (mul_le_mul_of_nonneg_left (hγbound γ hγ).1 hq.le)
      (mul_le_mul_of_nonneg_left (hγbound γ hγ).2 hq.le) ν
      (hνbound ν hν).1 (hνbound ν hν).2 _ hB.2.1.2 n

/-! Initial-block inverse bounds with a common radial constant for all subcritical charges. -/

/-- The initial positive unit block is retained in the full two-sided mass, including its
endpoint convention. -/
theorem twosided_initial_block_le_mass {Ω : Type*} (γ : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ) (ω : Ω) :
    initialUnitBlockMass γ (B ω).1 (Z ω) ≤ twoSidedReflectionMass γ B Z ω := by
  apply lintegral_mono
  intro t
  by_cases ht : 0 ≤ t ∧ t ≤ 1
  · simp only [ht, dite_true, twoSidedConditionedValue]
    rfl
  · simp only [ht, dite_false, ENNReal.ofReal_zero]
    exact zero_le

/-- A bounded drift range and one uniform lateral inverse moment give a uniform inverse
moment of the full mass. Its radial factor uses only the first half-path. -/
theorem twosided_inverse_moment_uniform_from_lateral
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Kγ Kν : Set ℝ)
    (B : ℝ → Ω → BrownianPath × BrownianPath) (Z : ℝ → Ω → Measure ℝ)
    (hData : ∀ γ ∈ Kγ, ∀ ν ∈ Kν,
      IsTwoSidedConditionedBrownianProcess P (B ν) ν ∧
        IsLateralGMCOf P γ (Z γ) ∧ IndepFun (B ν) (Z γ) P)
    (p N : ℝ) (hp : p < 0) (hνN : ∀ ν ∈ Kν, ν ≤ N)
    (L : ℝ≥0∞) (hL : L < ⊤)
    (hUnit : ∀ γ ∈ Kγ, (∫⁻ ω, Z γ ω (Ioc 0 1) ^ p ∂P) ≤ L) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Kγ, ∀ ν ∈ Kν,
      (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ (B ν) (Z γ) ω) p ∂P) ≤ C := by
  let θ : ℝ := (-p) * 2
  have hθ : 0 ≤ θ := mul_nonneg (neg_nonneg.mpr hp.le) (by norm_num)
  obtain ⟨C, hC, hOsc⟩ := isNegativeConditionedBrownianLaw_unitIncrement_exp_le θ N hθ
  refine ⟨C * L, ENNReal.mul_lt_top hC hL, ?_⟩
  intro γ hγ ν hν
  obtain ⟨hB, hZ, hi⟩ := hData γ hγ ν hν
  let X : Ω → BrownianPath := fun ω => (B ν ω).1
  have hX := hB.1
  let f : BrownianPath → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (Real.exp (θ * brownianUnitNorm (brownianShiftPath 0 p)))
  let g : Measure ℝ → ℝ≥0∞ := fun μ => μ (Icc 0 1) ^ p
  have hshift : Continuous (brownianShiftPath 0) :=
    continuous_brownianShiftPath.comp (continuous_const.prodMk continuous_id)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_const.mul (continuous_brownianUnitNorm.comp hshift).measurable))
  have hg : Measurable g := ENNReal.continuous_rpow_const.measurable.comp
    (Measure.measurable_coe measurableSet_Icc)
  have hprod := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    (hf.comp_aemeasurable hX.1) (hg.comp_aemeasurable hZ.2.2.2.1) ((hi.comp measurable_fst measurable_id).comp hf hg)
  trans ∫⁻ ω, f (X ω) * g (Z γ ω) ∂P
  · apply lintegral_mono_ae
    filter_upwards [(ae_of_ae_map hX.1 hX.2.2.2.1), hZ.2.2.2.2.1] with ω h0 hfin
    have hlow := (initialUnitBlockMass_ge γ hZ.1.le (X ω) (Z γ ω)).trans
      (twosided_initial_block_le_mass γ (B ν) (Z γ) ω)
    rw [h0, zero_sub] at hlow
    have h := ennreal_rpow_antitone_nonpos _ _ p hlow hp.le
    rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (hfin 0 1).ne,
      ennreal_exp_rpow] at h
    conv at h => rhs; lhs; rhs; rhs; equals (-p) * γ * brownianUnitNorm (brownianShiftPath 0 (X ω)) =>
      ring
    apply h.trans
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hZ.2.1.le (neg_nonneg.mpr hp.le)) (norm_nonneg _)
  exact le_of_eq_of_le hprod (mul_le_mul' ((lintegral_map' hf.aemeasurable hX.1).symm ▸ hOsc ν (hνN ν hν) _ hX.2 0) (by
    exact lateralGMC_Icc_moment_eq_Ioc P γ (Z γ) hZ 0 1 p (by norm_num) ▸ hUnit γ hγ))

/-! Proof of `DOZZ.twoSidedReflectionMass_moment_range`, with all compact-parameter moment inputs
discharged. -/

/-- The two-sided conditioned integral has every real moment below `4/γ²`, locally uniformly on
compact positive-drift and strict subcritical parameter ranges. See [KRV, Lemma 3.3] and its
proof in [KRV, §12.3]. -/
theorem _root_.DOZZ.twoSidedReflectionMass_moment_range
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Kγ Kν Kq : Set ℝ) (hKγ : IsCompact Kγ) (hKν : IsCompact Kν)
    (hKq : IsCompact Kq)
    (B : ℝ → Ω → BrownianPath × BrownianPath)
    (Z : ℝ → Ω → Measure ℝ)
    (hData : ∀ γ ∈ Kγ, ∀ ν ∈ Kν,
      IsTwoSidedConditionedBrownianProcess P (B ν) ν ∧
        IsLateralGMCOf P γ (Z γ) ∧ IndepFun (B ν) (Z γ) P)
    (hν : ∀ ν ∈ Kν, 0 < ν)
    (hq : ∀ γ ∈ Kγ, ∀ q ∈ Kq, q < 4 / γ ^ 2) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ γ ∈ Kγ, ∀ ν ∈ Kν, ∀ q ∈ Kq,
        (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ (B ν) (Z γ) ω) q ∂P) ≤ C := by
  classical
  by_cases hγne : Kγ.Nonempty
  · by_cases hνne : Kν.Nonempty
    · obtain ⟨νstar, hνstar⟩ := hνne
      have hZ : ∀ γ ∈ Kγ, IsLateralGMCOf P γ (Z γ) :=
        fun γ hγ => (hData γ hγ νstar hνstar).2.1
      obtain ⟨γ₀, hγ₀mem, hmin⟩ := hKγ.exists_isMinOn hγne continuous_id.continuousOn
      let g := sSup Kγ
      have hgm := hKγ.sSup_mem hγne
      have hg := (hZ g hgm).1
      have hg2 := (hZ g hgm).2.1
      have hγbound : ∀ γ ∈ Kγ, γ₀ ≤ γ ∧ γ ≤ g :=
        fun γ hγ => ⟨hmin hγ, le_csSup hKγ.bddAbove hγ⟩
      obtain ⟨ν₀, N, hν₀, hνbound⟩ :=
        conditioned_compact_positive_drift_bounds Kν hKν ⟨νstar, hνstar⟩ hν
      obtain ⟨l, u, δ, hl, hu, hδ, hend, hmargin⟩ :=
        lateralGMC_compact_moment_endpoints_across_one P Kγ Kq hKγ hKq hγne Z hZ hq
      obtain ⟨Y, Mg, hS⟩ := (hZ g hgm).2.2.2.2.2.2.2.2
      obtain ⟨Yc, hYc, -⟩ := hS.2.1.2
      obtain ⟨Cl, hCl, hRefl⟩ := twosided_reference_convex_moments_uniform
        P Y hS.1 Yc hYc g hg hg2 l (Or.inl hl) (hl.trans (div_pos (by norm_num) (sq_pos_of_pos hg)))
      obtain ⟨Cu, hCu, hRefu⟩ := twosided_reference_convex_moments_uniform
        P Y hS.1 Yc hYc g hg hg2 u (Or.inr hu.le) (by
          have hm := hmargin g hgm
          linarith)
      obtain ⟨Ll, hLl, hUnitl⟩ := twosided_lateral_unit_inverse_uniform
        P Kγ Z hZ l hl Cl hCl (fun γ hγ => hRefl γ (hZ γ hγ).1 (hγbound γ hγ).2)
      obtain ⟨Lu, hLu, hUnitu⟩ := twosided_lateral_unit_positive_uniform
        P Kγ Z hZ u (lt_trans zero_lt_one hu).le Cu hCu (fun γ hγ => hRefu γ (hZ γ hγ).1 (hγbound γ hγ).2)
      obtain ⟨Rl, hRl, hLower⟩ := twosided_inverse_moment_uniform_from_lateral
        P Kγ Kν B Z hData l N hl (fun ν hν => (hνbound ν hν).2) Ll hLl hUnitl
      obtain ⟨Ru, hRu, hUpper⟩ := twosided_positive_moment_uniform_from_lateral
        P Kγ Kν B Z hData u γ₀ g ν₀ N (lt_trans zero_lt_one hu) (hZ γ₀ hγ₀mem).1 hν₀
        hγbound hνbound Lu hLu hUnitu
      exact twoSidedReflectionMass_uniform_moments_of_endpoints P Kγ Kν Kq B Z hData
        l u (fun q hq => (hend q hq).1.le) (fun q hq => (hend q hq).2.le)
        Rl Ru hRl hRu hLower hUpper
    · refine ⟨0, bot_lt_top, ?_⟩
      intro γ hγ ν hν
      exact False.elim (hνne ⟨ν, hν⟩)
  · refine ⟨0, bot_lt_top, ?_⟩
    intro γ hγ
    exact False.elim (hγne ⟨γ, hγ⟩)

end DOZZ.Proofs
