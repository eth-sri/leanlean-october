/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Moments.WeightedCutoffSubunit
public import DOZZ.GMC.Moments.WeightedDyadic

@[expose] public section

open MeasureTheory
open scoped Distributions ENNReal NNReal

namespace DOZZ.Proofs

noncomputable def cutoffDyadicBallRadius (R : ℝ) (n : ℕ) : ℝ := R / (2 : ℝ) ^ n

noncomputable def cutoffDyadicBallWeight (γ α R : ℝ) (N n : ℕ) : ℝ≥0∞ :=
  if n ≤ N then ENNReal.ofReal ((cutoffDyadicBallRadius R (n + 1)) ^ (-γ * α)) else 0

noncomputable def weightedCutoffMomentScaleExponent (γ α p : ℝ) : ℝ :=
  γ * (Q γ - α) * p - γ ^ 2 * p ^ 2 / 2

noncomputable def cutoffWeightedPositiveSubunitScaleConstant (γ α p : ℝ) : ℝ≥0∞ :=
  let xi : ℝ := 2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2
  let eta : ℝ := weightedCutoffMomentScaleExponent γ α p
  let q : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) ^ eta)
  let refBase : ℝ≥0∞ := 1 + gmcReferenceMeasure (Metric.ball 0 (1 / 2))
  ENNReal.ofReal (2 ^ xi) * refBase +
    ENNReal.ofReal ((1 / 2 : ℝ) ^ (-γ * α * p) * 2 ^ xi) * refBase * (1 - q)⁻¹

theorem cutoffWeightedGmcBallMass_le_positive_dyadic_cover
    (μ : Measure ℂ) (γ α : ℝ) (z : ℂ) (R δ : ℝ) (N : ℕ)
    (hγ : 0 < γ) (hα : 0 < α) (hR : 0 < R) (hδ : 0 < δ)
    (hNlo : cutoffDyadicBallRadius R (N + 1) ≤ δ) :
    (∫⁻ x in Metric.ball z R, ENNReal.ofReal ((‖x - z‖ + δ) ^ (-γ * α)) ∂μ) ≤
      ENNReal.ofReal (δ ^ (-γ * α)) * μ (Metric.ball z δ) +
        ∑' n : ℕ, (if n ≤ N then
          ENNReal.ofReal ((cutoffDyadicBallRadius R (n + 1)) ^ (-γ * α)) *
            μ (Metric.ball z (cutoffDyadicBallRadius R n)) else 0) := by
  classical
  let coreTerm : ℂ → ℝ≥0∞ := (Metric.ball z δ).indicator (fun _ => ENNReal.ofReal (δ ^ (-γ * α)))
  let shellTerm : ℕ → ℂ → ℝ≥0∞ := fun n =>
    (Metric.ball z (cutoffDyadicBallRadius R n)).indicator (fun _ => cutoffDyadicBallWeight γ α R N n)
  have hexp : -γ * α < 0 := by linarith only [mul_pos hγ hα]
  have hpoint (x : ℂ) : (Metric.ball z R).indicator (fun x => ENNReal.ofReal ((‖x - z‖ + δ) ^ (-γ * α))) x ≤
      coreTerm x + ∑' n : ℕ, shellTerm n x := by
    by_cases hx : x ∈ Metric.ball z R
    · have hd : ‖x - z‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      by_cases hcore : ‖x - z‖ < δ
      · have hxcore : x ∈ Metric.ball z δ := by simpa [Metric.mem_ball, dist_eq_norm] using hcore
        have hw := ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hδ (le_add_of_nonneg_left (norm_nonneg _)) hexp.le)
        simpa [coreTerm, hx, hxcore] using hw.trans le_self_add
      · have hδd : δ ≤ ‖x - z‖ := le_of_not_gt hcore
        obtain ⟨n, hlow, hhigh⟩ := exists_dyadic_shell_index (lt_of_lt_of_le hδ hδd) hd
        have hnle : n ≤ N := by
          by_contra hn
          have hrad : cutoffDyadicBallRadius R n ≤ cutoffDyadicBallRadius R (N + 1) :=
            div_le_div_of_nonneg_left hR.le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
          exact not_lt_of_ge hδd (lt_of_lt_of_le hhigh (hrad.trans hNlo))
        have hball : x ∈ Metric.ball z (cutoffDyadicBallRadius R n) := by
          simpa [cutoffDyadicBallRadius, Metric.mem_ball, dist_eq_norm] using hhigh
        have hw := ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
          (by dsimp [cutoffDyadicBallRadius]; positivity) (by dsimp [cutoffDyadicBallRadius]; linarith) hexp.le)
        have hs : shellTerm n x = ENNReal.ofReal ((cutoffDyadicBallRadius R (n + 1)) ^ (-γ * α)) := by
          simp [shellTerm, hball, cutoffDyadicBallWeight, hnle]
        simpa [hx] using hw.trans (hs.symm.le.trans ((ENNReal.le_tsum (f := fun j => shellTerm j x) n).trans le_add_self))
    · simp [hx]
  calc _ = ∫⁻ x, (Metric.ball z R).indicator (fun x => ENNReal.ofReal ((‖x - z‖ + δ) ^ (-γ * α))) x ∂μ :=
        (lintegral_indicator Metric.isOpen_ball.measurableSet _).symm
    _ ≤ ∫⁻ x, coreTerm x + ∑' n : ℕ, shellTerm n x ∂μ := lintegral_mono hpoint
    _ = (∫⁻ x, coreTerm x ∂μ) + ∑' n : ℕ, ∫⁻ x, shellTerm n x ∂μ := by
        rw [lintegral_add_left' (measurable_const.indicator Metric.isOpen_ball.measurableSet).aemeasurable,
          lintegral_tsum fun n => (measurable_const.indicator Metric.isOpen_ball.measurableSet).aemeasurable]
    _ = _ := by
        rw [show ∫⁻ x, coreTerm x ∂μ = ENNReal.ofReal (δ ^ (-γ * α)) * μ (Metric.ball z δ) from
          lintegral_indicator_const Metric.isOpen_ball.measurableSet _]
        congr 1; refine tsum_congr fun n => ?_
        rw [show ∫⁻ x, shellTerm n x ∂μ = cutoffDyadicBallWeight γ α R N n * μ (Metric.ball z (cutoffDyadicBallRadius R n)) from
          lintegral_indicator_const Metric.isOpen_ball.measurableSet _]
        simp [cutoffDyadicBallWeight]

theorem cutoffWeightedGmcBallMoment_positive_subunit_scale_formula
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ α : ℝ) (hγ : 0 < γ) (hα : 0 < α) (z : ℂ) (R p : ℝ)
    (hR : 0 < R) (hR1 : R ≤ 1 / 2) (hchart : ‖z‖ + 2 * R ≤ 1)
    (hp : 0 < p) (hp1 : p ≤ 1)
    (hpRange : p < min (4 / γ ^ 2) (2 / γ * (Q γ - α))) :
    cutoffWeightedPositiveSubunitScaleConstant γ α p < ⊤ ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ R →
      (∫⁻ ω, ENNReal.rpow (cutoffWeightedGmcBallMass P Xc γ α z R δ ω) p ∂P) ≤
          cutoffWeightedPositiveSubunitScaleConstant γ α p *
            ENNReal.ofReal (R ^ weightedCutoffMomentScaleExponent γ α p)) := by
  classical
  let xi : ℝ := 2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2
  let eta : ℝ := weightedCutoffMomentScaleExponent γ α p
  let q : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) ^ eta)
  let scale : ℝ≥0∞ := ENNReal.ofReal (R ^ eta)
  let shellConst : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) ^ (-γ * α * p) * 2 ^ xi) * scale
  let refBase : ℝ≥0∞ := 1 + gmcReferenceMeasure (Metric.ball 0 (1 / 2))
  let coreConst : ℝ≥0∞ := ENNReal.ofReal (2 ^ xi) * scale * refBase
  let C : ℝ≥0∞ := ENNReal.ofReal (2 ^ xi) * refBase +
    ENNReal.ofReal ((1 / 2 : ℝ) ^ (-γ * α * p) * 2 ^ xi) * refBase * (1 - q)⁻¹
  have hEtaDyad : -γ * α * p + xi = eta := by
    dsimp [eta, xi, weightedCutoffMomentScaleExponent, Q]; field_simp [hγ.ne']; ring
  have hetaPos : 0 < eta := weightedGmcMomentExponent_pos_of_sharp_range hγ hp hpRange
  have hq : q < 1 := ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hetaPos)
  have hgeom : (1 - q)⁻¹ < ⊤ := lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr fun h =>
    not_le_of_gt hq (tsub_eq_zero_iff_le.mp h))
  have hrefBase : refBase < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
    (measure_mono (Set.subset_univ _)).trans_lt (lt_top_iff_ne_top.mpr gmcReferenceMeasure_univ_ne_top)⟩
  change C < ⊤ ∧ (∀ δ : ℝ, 0 < δ → δ ≤ R →
    (∫⁻ ω, ENNReal.rpow (cutoffWeightedGmcBallMass P Xc γ α z R δ ω) p ∂P) ≤ C * scale)
  refine ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hrefBase,
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hrefBase) hgeom⟩, fun δ hδ hδR => ?_⟩
  obtain ⟨N, hNlo, hNhi⟩ : ∃ N : ℕ, cutoffDyadicBallRadius R (N + 1) ≤ δ ∧ δ ≤ cutoffDyadicBallRadius R N := by
    by_cases hδeq : δ = R
    · exact ⟨0, by simp [cutoffDyadicBallRadius, hδeq]; linarith, by simp [cutoffDyadicBallRadius, hδeq]⟩
    · obtain ⟨N, hlow, hhigh⟩ := exists_dyadic_shell_index hδ (lt_of_le_of_ne hδR hδeq)
      exact ⟨N, hlow, hhigh.le⟩
  let coreCoeff : ℝ≥0∞ := ENNReal.ofReal (δ ^ (-γ * α))
  let coreMass (ω : Ω) : ℝ≥0∞ := regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z δ)
  let shellMass (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
    regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z (cutoffDyadicBallRadius R n))
  let shellCoeff (n : ℕ) : ℝ≥0∞ := cutoffDyadicBallWeight γ α R N n
  have hcoreMassMeas : AEMeasurable coreMass P :=
    regularizedGMC_mass_aemeasurable P X hX Xc hXc γ (Real.log (1 / δ)) (Metric.ball z δ) Metric.isOpen_ball.measurableSet
  have hshellMassMeas (n : ℕ) : AEMeasurable (shellMass n) P :=
    regularizedGMC_mass_aemeasurable P X hX Xc hXc γ (Real.log (1 / δ))
      (Metric.ball z (cutoffDyadicBallRadius R n)) Metric.isOpen_ball.measurableSet
  have hmoment : (∫⁻ ω, ENNReal.rpow (cutoffWeightedGmcBallMass P Xc γ α z R δ ω) p ∂P) ≤
      coreCoeff ^ p * (∫⁻ ω, ENNReal.rpow (coreMass ω) p ∂P) +
        ∑' n : ℕ, shellCoeff n ^ p * (∫⁻ ω, ENNReal.rpow (shellMass n ω) p ∂P) := by
    calc _ ≤ ∫⁻ ω, ENNReal.rpow (coreCoeff * coreMass ω) p + ∑' n : ℕ, ENNReal.rpow (shellCoeff n * shellMass n ω) p ∂P :=
          lintegral_mono fun ω =>
            (ENNReal.rpow_le_rpow (by
              simpa [cutoffWeightedGmcBallMass, coreCoeff, coreMass, shellCoeff, cutoffDyadicBallWeight, shellMass, mul_comm] using
                cutoffWeightedGmcBallMass_le_positive_dyadic_cover (regularizedGMC P Xc γ (Real.log (1 / δ)) ω)
                  γ α z R δ N hγ hα hR hδ hNlo) hp.le).trans
              ((ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1).trans
                (add_le_add_right (ennreal_rpow_tsum_le_tsum_rpow (fun n => shellCoeff n * shellMass n ω) hp hp1) _))
      _ = (∫⁻ ω, ENNReal.rpow (coreCoeff * coreMass ω) p ∂P) + ∑' n : ℕ, ∫⁻ ω, ENNReal.rpow (shellCoeff n * shellMass n ω) p ∂P := by
          rw [lintegral_add_left' (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable (aemeasurable_const.mul hcoreMassMeas)),
            lintegral_tsum fun n => ENNReal.continuous_rpow_const.measurable.comp_aemeasurable (aemeasurable_const.mul (hshellMassMeas n))]
      _ = _ := by
          congr 1
          · rw [lintegral_congr fun ω => ENNReal.mul_rpow_of_nonneg _ _ hp.le,
              lintegral_const_mul'' _ (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hcoreMassMeas)]
          · exact tsum_congr fun n => by
              rw [lintegral_congr fun ω => ENNReal.mul_rpow_of_nonneg _ _ hp.le,
                lintegral_const_mul'' _ (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable (hshellMassMeas n))]
  have hcoreMomentBound : coreCoeff ^ p * (∫⁻ ω, ENNReal.rpow (coreMass ω) p ∂P) ≤ coreConst := by
    have hcoreScale := regularizedGMC_openBall_subunit_scale_bound P X hX Xc hXc γ z δ δ p hδ
      (by linarith [hδR, hR1]) hδ le_rfl (by linarith only [hchart, hδR]) hp.le hp1
    have hcoreReal : δ ^ (-γ * α * p) * (2 * δ) ^ xi ≤ 2 ^ xi * R ^ eta := by
      have heq : δ ^ (-γ * α * p) * (2 * δ) ^ xi = 2 ^ xi * δ ^ eta := by
        rw [Real.mul_rpow (by norm_num) hδ.le, show δ ^ (-γ * α * p) * (2 ^ xi * δ ^ xi) =
          2 ^ xi * (δ ^ (-γ * α * p) * δ ^ xi) by ring, ← Real.rpow_add hδ, hEtaDyad]
      rw [heq]; gcongr
    calc _ ≤ ENNReal.ofReal (δ ^ (-γ * α * p)) * (ENNReal.ofReal ((2 * δ) ^ xi) * refBase) := by
          rw [show coreCoeff ^ p = ENNReal.ofReal (δ ^ (-γ * α * p)) by
            dsimp [coreCoeff]; rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hδ _), ← Real.rpow_mul hδ.le]]
          gcongr
      _ = ENNReal.ofReal (δ ^ (-γ * α * p) * (2 * δ) ^ xi) * refBase := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _)]
      _ ≤ ENNReal.ofReal (2 ^ xi * R ^ eta) * refBase := by gcongr
      _ = coreConst := by
          dsimp [coreConst, scale]; rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) xi)]
  have htermBound (n : ℕ) : shellCoeff n ^ p * (∫⁻ ω, ENNReal.rpow (shellMass n ω) p ∂P) ≤
      shellConst * q ^ n * refBase := by
    by_cases hn : n ≤ N
    · have hradN : cutoffDyadicBallRadius R N ≤ cutoffDyadicBallRadius R n :=
        div_le_div_of_nonneg_left hR.le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
      have hRn : cutoffDyadicBallRadius R n ≤ R :=
        (div_le_iff₀ (by positivity)).2 (le_mul_of_one_le_right hR.le (one_le_pow₀ (by norm_num)))
      have hscale := regularizedGMC_openBall_subunit_scale_bound P X hX Xc hXc γ z
        (cutoffDyadicBallRadius R n) δ p (by dsimp [cutoffDyadicBallRadius]; positivity)
        (hRn.trans hR1) hδ (hNhi.trans hradN) (by linarith only [hchart, hRn]) hp.le hp1
      have hradpos : 0 < cutoffDyadicBallRadius R (n + 1) := by dsimp [cutoffDyadicBallRadius]; positivity
      have hprod : (cutoffDyadicBallRadius R (n + 1)) ^ (-γ * α * p) * (2 * cutoffDyadicBallRadius R n) ^ xi =
          ((1 / 2 : ℝ) ^ (-γ * α * p) * 2 ^ xi) * R ^ eta * ((1 / 2 : ℝ) ^ eta) ^ n := by
        have h1 : cutoffDyadicBallRadius R (n + 1) = (R * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ n := by
          dsimp [cutoffDyadicBallRadius]; rw [pow_succ, div_pow]; field_simp; ring
        have h2 : 2 * cutoffDyadicBallRadius R n = (2 * R) * (1 / 2 : ℝ) ^ n := by
          dsimp [cutoffDyadicBallRadius]; rw [div_pow]; field_simp
        rw [h1, h2, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow hR.le (by norm_num), Real.mul_rpow (by norm_num) hR.le,
          ← Real.rpow_natCast_mul (by norm_num) n, ← Real.rpow_natCast_mul (by norm_num) n,
          ← Real.rpow_mul_natCast (by norm_num) eta n]
        have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
        calc _ = ((1 / 2 : ℝ) ^ (-γ * α * p) * 2 ^ xi) * (R ^ (-γ * α * p) * R ^ xi) *
                ((1 / 2 : ℝ) ^ ((n : ℝ) * (-γ * α * p)) * (1 / 2 : ℝ) ^ ((n : ℝ) * xi)) := by ring
          _ = ((1 / 2 : ℝ) ^ (-γ * α * p) * 2 ^ xi) * R ^ (-γ * α * p + xi) *
                (1 / 2 : ℝ) ^ ((n : ℝ) * (-γ * α * p) + (n : ℝ) * xi) := by
                rw [← Real.rpow_add hR, ← Real.rpow_add hhalf]
          _ = _ := by rw [hEtaDyad, show (n : ℝ) * (-γ * α * p) + (n : ℝ) * xi = eta * n by rw [← hEtaDyad]; ring]
      calc _ ≤ ENNReal.ofReal ((cutoffDyadicBallRadius R (n + 1)) ^ (-γ * α * p)) *
              (ENNReal.ofReal ((2 * cutoffDyadicBallRadius R n) ^ xi) * refBase) := by
            rw [show shellCoeff n ^ p = ENNReal.ofReal ((cutoffDyadicBallRadius R (n + 1)) ^ (-γ * α * p)) by
              simp only [shellCoeff, cutoffDyadicBallWeight, hn, ite_true,
                ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hradpos _), ← Real.rpow_mul hradpos.le]]
            gcongr
        _ = ENNReal.ofReal ((cutoffDyadicBallRadius R (n + 1)) ^ (-γ * α * p) *
              (2 * cutoffDyadicBallRadius R n) ^ xi) * refBase := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hradpos.le _)]
        _ = shellConst * q ^ n * refBase := by
            rw [hprod]; dsimp [shellConst, q, scale]
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
    · simp [shellCoeff, cutoffDyadicBallWeight, hn, ENNReal.zero_rpow_of_pos hp]
  have hsumBound : (∑' n : ℕ, shellCoeff n ^ p * (∫⁻ ω, ENNReal.rpow (shellMass n ω) p ∂P)) ≤
      shellConst * refBase * (1 - q)⁻¹ :=
    (ENNReal.tsum_le_tsum htermBound).trans_eq (by
      rw [tsum_congr fun n => show shellConst * q ^ n * refBase = (shellConst * refBase) * q ^ n by ring,
        ENNReal.tsum_mul_left, ENNReal.tsum_geometric])
  exact hmoment.trans ((add_le_add hcoreMomentBound hsumBound).trans_eq (by
    dsimp [C, coreConst, shellConst, scale]; rw [add_mul]; ring))

end DOZZ.Proofs
