/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Statements.Defs.IsGMCOf
public import DOZZ.GMC.AdmissibleGMCRestriction
public import DOZZ.GMC.Moments.RegularizedScale
public import DOZZ.GMC.Moments.ChaosLawFDDLimit
public import DOZZ.GMC.Moments.ScaleLimit
public import DOZZ.GMC.Construction.RegularizedGMCExpectedMeasure
public import DOZZ.GMC.Moments.OpenBallApproximation
public import DOZZ.GMC.Moments.ExactScaleBallMoment
public import DOZZ.GMC.Annulus.PositiveRoot
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Exact affine scaling of actual finite-cutoff open-ball masses. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Distributions ENNReal NNReal BoundedContinuousFunction

namespace DOZZ.Proofs

/-- For actual circle cutoff measures, affine scaling preserves the full ball-mass law,
including the independent scalar Gaussian and the corresponding change of cutoff. -/
theorem regularizedGMC_affine_openBall_mass_law_CutoffScale
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    {a : ℂ} {c R r : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hR : 0 < R) (hRsmall : R < 1) (hTsmall : ‖a‖ + c * R < 1)
    (hsourceCut : ∀ x : {z : ℂ // z ∈ Metric.closedBall (0 : ℂ) R},
      ‖x.1‖ + Real.exp (-r) ≤ 1)
    (htargetCut : ∀ x : {z : ℂ // z ∈ Metric.closedBall (0 : ℂ) R},
      ‖a + c • x.1‖ + Real.exp (-(r - Real.log c)) ≤ 1) :
    Measure.map (fun ω : Ω => fun _ : Fin 1 =>
      (regularizedGMC P Xc γ (r - Real.log c) ω (Metric.ball a (c * R))).toReal) P =
    Measure.map (fun p : Ω × ℝ => fun _ : Fin 1 =>
      c ^ 2 * Real.exp (γ * p.2 - γ ^ 2 / 2 * (-Real.log c)) *
        (regularizedGMC P Xc γ r p.1 (Metric.ball 0 R)).toReal)
      (P.prod (gaussianReal 0 ⟨-Real.log c,
        neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩)) := by
  classical
  let _ : IsProbabilityMeasure P := hX.1
  let G : Measure ℝ := gaussianReal 0 ⟨-Real.log c, neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩
  let f : ℕ → BoundedContinuousFunction ℂ ℝ := openBallAffineApprox a c R
  let g : ℕ → BoundedContinuousFunction ℂ ℝ := openBallApprox 0 R
  have hfSupp (n : ℕ) : tsupport (f n : ℂ → ℝ) ⊆ Metric.closedBall a (c * R) :=
    openBallAffineApprox_tsupport_subset hc n
  have htargetUnit : ∀ x ∈ Metric.closedBall a (c * R), ‖x‖ ≤ 1 := fun x hx => by
    have hx' : ‖x - a‖ ≤ c * R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have h := norm_add_le (x - a) a; rw [sub_add_cancel] at h; linarith
  have hsourceUnit : ∀ x ∈ Metric.closedBall (0 : ℂ) R, ‖x‖ ≤ 1 := fun x hx =>
    (by simpa [Metric.mem_closedBall] using hx : ‖x‖ ≤ R).trans hRsmall.le
  let scale : ℝ → ℝ := fun w => c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 * (-Real.log c))
  have hscale : Measurable scale := by dsimp [scale]; fun_prop
  have hfst : Measure.map (Prod.fst : Ω × ℝ → Ω) (P.prod G) = P := measurePreserving_fst.map_eq
  have htargetIntM (n : ℕ) : AEMeasurable (fun ω => ∫ x, f n x ∂regularizedGMC P Xc γ (r - Real.log c) ω) P :=
    regularizedGMC_test_integral_aemeasurable P X hX Xc hXc γ (r - Real.log c)
      (Metric.closedBall a (c * R)) Metric.isClosed_closedBall.measurableSet htargetUnit
      (f n) (f n).continuous.measurable
      (boundedContinuousFunction_eq_zero_off_tsupport_subset (f n) _ (hfSupp n))
  have hsourceIntM (n : ℕ) : AEMeasurable (fun ω => ∫ x, g n x ∂regularizedGMC P Xc γ r ω) P :=
    regularizedGMC_test_integral_aemeasurable P X hX Xc hXc γ r
      (Metric.closedBall 0 R) Metric.isClosed_closedBall.measurableSet hsourceUnit
      (g n) (g n).continuous.measurable
      (boundedContinuousFunction_eq_zero_off_tsupport_subset (g n) _ (openBallApprox_tsupport_subset 0 R n))
  have hcompFst {h : Ω → ℝ} (hh : AEMeasurable h P) : AEMeasurable (fun p : Ω × ℝ => h p.1) (P.prod G) :=
    (hfst.symm ▸ hh).comp_aemeasurable measurable_fst.aemeasurable
  have hballM (t : ℝ) (z : ℂ) (ρ : ℝ) :
      AEMeasurable (fun ω => (regularizedGMC P Xc γ t ω (Metric.ball z ρ)).toReal) P :=
    ENNReal.measurable_toReal.comp_aemeasurable
      ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp
        (regularizedGMC_measurable P X hX Xc hXc γ t)).aemeasurable
  have htargetCoordConv (_ : Fin 1) :
      TendstoInMeasure P (fun n ω => ∫ x, f n x ∂regularizedGMC P Xc γ (r - Real.log c) ω) atTop
        (fun ω => (regularizedGMC P Xc γ (r - Real.log c) ω (Metric.ball a (c * R))).toReal) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (htargetIntM n).aestronglyMeasurable)
      ((regularizedGMC_finite_ae P X hX Xc hXc γ (r - Real.log c)).mono fun ω hfin => by
        let _ := hfin
        simpa [Measure.real_def] using openBallAffineApprox_integral_tendsto hc (regularizedGMC P Xc γ (r - Real.log c) ω))
  have hsourceConv :
      TendstoInMeasure P (fun n ω => ∫ x, g n x ∂regularizedGMC P Xc γ r ω) atTop
        (fun ω => (regularizedGMC P Xc γ r ω (Metric.ball 0 R)).toReal) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hsourceIntM n).aestronglyMeasurable)
      ((regularizedGMC_finite_ae P X hX Xc hXc γ r).mono fun ω hfin => by
        let _ := hfin
        simpa [Measure.real_def, g] using openBallApprox_integral_tendsto 0 R (regularizedGMC P Xc γ r ω))
  have hcutoffLaw (n : ℕ) :
      Measure.map (fun ω (_ : Fin 1) => ∫ x, f n x ∂regularizedGMC P Xc γ (r - Real.log c) ω) P =
      Measure.map (fun p : Ω × ℝ => fun _ : Fin 1 => scale p.2 * ∫ x, g n x ∂regularizedGMC P Xc γ r p.1)
        (P.prod G) := by
    have h := regularizedGMC_affine_cutoff_test_vector_law P X hX Xc hXc γ
      (a := a) (c := c) (R := R) (r := r) hc hc1 hR hsourceCut htargetCut hsourceUnit htargetUnit
      (fun _ : Fin 1 => f n) (fun _ x => (openBallApproxFun_bounds 0 R n _).1) (fun _ => hfSupp n)
    simpa [scale, G, openBallAffineApprox_comp_affine a c R hc.ne' n] using h
  exact gmc_limit_test_vector_law
    (fun n ω _ => ∫ x, f n x ∂regularizedGMC P Xc γ (r - Real.log c) ω)
    (fun n p _ => scale p.2 * ∫ x, g n x ∂regularizedGMC P Xc γ r p.1) _ _
    (fun n => aemeasurable_pi_iff.2 fun _ => htargetIntM n)
    (fun n => aemeasurable_pi_iff.2 fun _ => (hscale.comp_aemeasurable measurable_snd.aemeasurable).mul (hcompFst (hsourceIntM n)))
    (aemeasurable_pi_iff.2 fun _ => hballM _ _ _)
    (aemeasurable_pi_iff.2 fun _ => (hscale.comp_aemeasurable measurable_snd.aemeasurable).mul (hcompFst (hballM _ _ _)))
    hcutoffLaw htargetCoordConv
    (fun _ => tendstoInMeasure_mul_snd_of_tendstoInMeasure _ _ scale hscale hsourceConv)

/-- Radius-form finite-cutoff scaling. The reference cutoff is shifted by `log(s/R)`;
its circle radius is consequently the original circle radius multiplied by `R/s`.
The two explicit radius guards ensure all averaging circles stay in the exact chart. -/
theorem regularizedGMC_local_ball_moment_scale
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (z : ℂ) {s R t : ℝ} (hs : 0 < s) (hsR : s ≤ R) (hR : 0 < R)
    (hR1 : R < 1) (hz : ‖z‖ + s < 1)
    (hbase : R + Real.exp (-t) * (R / s) ≤ 1)
    (htarget : ‖z‖ + s + Real.exp (-t) ≤ 1) (p : ℝ) :
    gmcMassMoment P (regularizedGMC P Xc γ t) (Metric.ball z s) p =
      ENNReal.ofReal ((s / R) ^ (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2)) *
        gmcMassMoment P (regularizedGMC P Xc γ (t + Real.log (s / R)))
          (Metric.ball 0 R) p := by
  classical
  let _ : IsProbabilityMeasure P := hX.1
  set c := s / R; set r := t + Real.log c
  have hc : 0 < c := div_pos hs hR
  have hc1 : c ≤ 1 := (div_le_one hR).mpr hsR
  have hsEq : c * R = s := div_mul_cancel₀ s hR.ne'
  have hrc : r - Real.log c = t := add_sub_cancel_right t _
  have hsource : ∀ x : {w : ℂ // w ∈ Metric.closedBall (0 : ℂ) R}, ‖x.1‖ + Real.exp (-r) ≤ 1 := fun x => by
    have hx : ‖x.1‖ ≤ R := by simpa [Metric.mem_closedBall] using x.2
    rw [show Real.exp (-r) = Real.exp (-t) * (R / s) by
      rw [show -r = -t + -Real.log c by dsimp [r]; ring, Real.exp_add, Real.exp_neg, Real.exp_log hc, inv_div]]
    linarith
  have htar : ∀ x : {w : ℂ // w ∈ Metric.closedBall (0 : ℂ) R},
      ‖z + c • x.1‖ + Real.exp (-(r - Real.log c)) ≤ 1 := fun x => by
    have hx : ‖x.1‖ ≤ R := by simpa [Metric.mem_closedBall] using x.2
    have hn : ‖z + c • x.1‖ ≤ ‖z‖ + s := (norm_add_le _ _).trans <| by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]; nlinarith
    rw [hrc]; linarith
  let G : Measure ℝ := gaussianReal 0 ⟨-Real.log c, neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩
  let scale : ℝ → ℝ := fun w => c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 * (-Real.log c))
  have hscale : Measurable scale := by dsimp [scale]; fun_prop
  have hLaw := regularizedGMC_affine_openBall_mass_law_CutoffScale P X hX γ Xc hXc
    (a := z) (c := c) (R := R) (r := r) hc hc1 hR hR1 (by rwa [hsEq]) hsource htar
  rw [hrc, hsEq] at hLaw
  let ψ : (Fin 1 → ℝ) → ℝ≥0∞ := fun v => ENNReal.rpow (ENNReal.ofReal (v 0)) p
  have hψ : Measurable ψ := by dsimp [ψ]; fun_prop
  have hballM (u : ℝ) (w : ℂ) (ρ : ℝ) : AEMeasurable (fun ω => regularizedGMC P Xc γ u ω (Metric.ball w ρ)) P :=
    ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp (regularizedGMC_measurable P X hX Xc hXc γ u)).aemeasurable
  have hfst : Measure.map (Prod.fst : Ω × ℝ → Ω) (P.prod G) = P := measurePreserving_fst.map_eq
  have hsM : AEMeasurable (fun q : Ω × ℝ => scale q.2 * (regularizedGMC P Xc γ r q.1 (Metric.ball 0 R)).toReal) (P.prod G) :=
    (hscale.comp_aemeasurable measurable_snd.aemeasurable).mul
      ((hfst.symm ▸ (ENNReal.measurable_toReal.comp_aemeasurable (hballM r 0 R))).comp_aemeasurable measurable_fst.aemeasurable)
  calc gmcMassMoment P (regularizedGMC P Xc γ t) (Metric.ball z s) p
      = ∫⁻ v, ψ v ∂Measure.map (fun ω (_ : Fin 1) => (regularizedGMC P Xc γ t ω (Metric.ball z s)).toReal) P := by
        rw [gmcMassMoment, lintegral_map' hψ.aemeasurable
          (aemeasurable_pi_iff.2 fun _ => ENNReal.measurable_toReal.comp_aemeasurable (hballM t z s))]
        exact lintegral_congr_ae ((regularizedGMC_finite_ae P X hX Xc hXc γ t).mono fun ω hfin => by
          let _ := hfin; simp [ψ, ENNReal.ofReal_toReal (measure_ne_top _ _)])
    _ = ∫⁻ v, ψ v ∂Measure.map (fun q : Ω × ℝ => fun _ : Fin 1 =>
          scale q.2 * (regularizedGMC P Xc γ r q.1 (Metric.ball 0 R)).toReal) (P.prod G) := by rw [hLaw]
    _ = ∫⁻ q : Ω × ℝ, (regularizedGMC P Xc γ r q.1 (Metric.ball 0 R)) ^ p * (ENNReal.ofReal (scale q.2)) ^ p ∂P.prod G := by
        rw [lintegral_map' hψ.aemeasurable (aemeasurable_pi_iff.2 fun _ => hsM)]
        refine lintegral_congr_ae ((measurePreserving_fst.quasiMeasurePreserving.ae
          (regularizedGMC_finite_ae P X hX Xc hXc γ r)).mono fun q hfin => ?_)
        let _ := hfin; have ht' := measure_ne_top (regularizedGMC P Xc γ r q.1) (Metric.ball 0 R)
        simp only [ψ, ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ht']
        simpa [mul_comm] using ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ht' p
    _ = gmcMassMoment P (regularizedGMC P Xc γ r) (Metric.ball 0 R) p *
          ∫⁻ w, (ENNReal.ofReal (scale w)) ^ p ∂G := by
        rw [lintegral_prod_mul (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable (hballM r 0 R))
          (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable (ENNReal.measurable_ofReal.comp_aemeasurable hscale.aemeasurable)),
          gmcMassMoment]
    _ = _ := by rw [gaussianScaleFactor_rpow_integral γ c p hc hc1]; ac_rfl

/-- Spatial Hölder in the extended positive reals, including zero and infinite integrals. -/
theorem ennreal_lintegral_rpow_le_mass_rpow_mul_lintegral_rpow
    {S : Type*} [MeasurableSpace S] (ν : Measure S) (f : S → ℝ≥0∞)
    (hf : AEMeasurable f ν) (p : ℝ) (hp : 1 ≤ p) :
    (∫⁻ x, f x ∂ν) ^ p ≤ (ν univ) ^ (p - 1) * ∫⁻ x, (f x) ^ p ∂ν := by
  rcases hp.eq_or_lt with rfl | hp
  · simp
  · have hc : p.HolderConjugate (p / (p - 1)) := Real.holderConjugate_iff.mpr
      ⟨hp, by field_simp [ne_of_gt (by linarith : 0 < p), ne_of_gt (by linarith : 0 < p - 1)]; ring⟩
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hc hf (aemeasurable_const : AEMeasurable (fun _ : S => (1 : ℝ≥0∞)) ν)
    simp only [Pi.mul_apply, ENNReal.one_rpow, mul_one, lintegral_one] at h
    have hpow := ENNReal.rpow_le_rpow h (by linarith : 0 ≤ p)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel (by linarith), ENNReal.rpow_one,
      show 1 / (p / (p - 1)) * p = p - 1 by field_simp [ne_of_gt (by linarith : 0 < p), ne_of_gt (by linarith : 0 < p - 1)],
      mul_comm] at hpow
    exact hpow

/-- The actual mass at a coarse cutoff has a uniform higher-moment estimate on every bounded
Borel chart. The reference measure and covariance remainder both appear explicitly. -/
theorem regularizedGMC_coarse_chart_moment_upper
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ R T p : ℝ) (hR : 0 ≤ R) (hp : 1 ≤ p)
    (O : Set ℂ) (hO : MeasurableSet O) (hchart : ∀ x ∈ O, ‖x‖ ≤ R)
    (r : ℝ) (hr : 0 ≤ r) (hrT : r ≤ T) :
    gmcMassMoment P (regularizedGMC P Xc γ r) O p ≤
      (gmcReferenceMeasure O) ^ p * ENNReal.ofReal
        (Real.exp (γ ^ 2 * (p ^ 2 - p) / 2 * (T + gmcCircleChartRemainder R))) := by
  let _ := hX.1
  let _ : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
  have hW := measurable_gmcCircleWickDensity P X Xc hXc γ r
  change (∫⁻ ω, (regularizedGMC P Xc γ r ω O) ^ p ∂P) ≤ _
  calc _ ≤ ∫⁻ ω, (gmcReferenceMeasure O) ^ (p - 1) *
            ∫⁻ x in O, (gmcCircleWickDensity P Xc γ r ω x) ^ p ∂gmcReferenceMeasure ∂P :=
        lintegral_mono fun ω => by
          rw [regularizedGMC_mass_eq_wick_lintegral P X Xc hXc γ r O hO ω]
          simpa only [Measure.restrict_apply_univ] using
            ennreal_lintegral_rpow_le_mass_rpow_mul_lintegral_rpow (gmcReferenceMeasure.restrict O)
              (gmcCircleWickDensity P Xc γ r ω) (hW.comp (measurable_const.prodMk measurable_id)).aemeasurable p hp
    _ = (gmcReferenceMeasure O) ^ (p - 1) *
          ∫⁻ x in O, ∫⁻ ω, (gmcCircleWickDensity P Xc γ r ω x) ^ p ∂P ∂gmcReferenceMeasure := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (measure_ne_top _ _)),
          lintegral_lintegral_swap (ENNReal.continuous_rpow_const.measurable.comp hW).aemeasurable]
    _ ≤ (gmcReferenceMeasure O) ^ (p - 1) * (gmcReferenceMeasure O *
          ENNReal.ofReal (Real.exp (γ ^ 2 * (p ^ 2 - p) / 2 * (T + gmcCircleChartRemainder R)))) :=
        mul_le_mul' le_rfl ((setLIntegral_mono' hO fun x hx =>
          gmcCircleWickDensity_coarse_convex_moment_bound P X hX Xc hXc γ R T p hR
            (Or.inr hp) r hr hrT x (hchart x hx)).trans_eq (by rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]))
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.rpow_one (gmcReferenceMeasure O),
          ← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, sub_add_cancel]

end DOZZ.Proofs
