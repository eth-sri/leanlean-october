/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Construction.AdmissibleCircleFiniteMass
public import DOZZ.GMC.FiniteChaosSmoothKahane
public import DOZZ.GMC.Moments.InversionMixedPotential

@[expose] public noncomputable section

namespace DOZZ.Proofs

open MeasureTheory
open scoped Distributions _root_.ENNReal _root_.NNReal

/-! Measurability of set masses for arbitrary weak-limit GMC versions. -/

/-- Every measurable-set evaluation of an arbitrary `IsGMCOf` version is a.e. measurable.
The measurable modification is supplied by the weak-limit measurable-version theorem. -/
theorem gmc_set_mass_aemeasurable_of_isGMCOf
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (A : Set ℂ) (hA : MeasurableSet A) :
    AEMeasurable (M · A) P := by
  obtain ⟨N, hNmeas, _hNfinite, hMN⟩ :=
    equatorGFF_GMC_measurable_version P X hX γ hγ hγ2 M hM
  have hEval : Measurable (fun ω => N ω A) :=
    (Measure.measurable_coe hA).comp hNmeas
  apply hEval.aemeasurable.congr
  filter_upwards [hMN] with ω hω
  rw [hω]

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped BoundedContinuousFunction Distributions _root_.ENNReal _root_.NNReal

/-! Exact affine scaling of open-ball masses for arbitrary `IsGMCOf` versions. -/

private theorem gmc_test_integral_aemeasurable_of_support
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (K : Set ℂ) (hK : MeasurableSet K)
    (hKunit : ∀ x ∈ K, ‖x‖ ≤ 1)
    (f : BoundedContinuousFunction ℂ ℝ)
    (hfzero : ∀ x, x ∉ K → f x = 0) :
    AEMeasurable (fun ω => ∫ x, f x ∂M ω) P := by
  obtain ⟨Xc, hXc, hMlim⟩ := hM.2
  have hcut (n : ℕ) :=
    regularizedGMC_test_integral_aemeasurable P X hX Xc hXc γ n K hK hKunit f
      f.continuous.measurable hfzero
  exact ((hMlim f).comp
    tendsto_natCast_atTop_atTop).aemeasurable hcut

/-- For a disk compactly contained in the logarithmic chart, the affine scaling law holds for its
mass, including the independent scalar Gaussian. The result applies to every `IsGMCOf` version. -/
theorem gmc_affine_openBall_mass_law
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    {a : ℂ} {c R : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hR : 0 < R) (hRsmall : R < 1) (hTsmall : ‖a‖ + c * R < 1) :
    Measure.map (fun ω : Ω => fun _ : Fin 1 =>
      (M ω (Metric.ball a (c * R))).toReal) P =
    Measure.map (fun p => fun _ =>
      c ^ 2 * Real.exp (γ * p.2 - γ ^ 2 / 2 * (-Real.log c)) *
        (M p.1 (Metric.ball 0 R)).toReal)
      (P.prod (gaussianReal 0 ⟨-Real.log c,
        neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩)) := by
  classical
  let : IsProbabilityMeasure P := hX.1
  let σ : ℝ := -Real.log c
  let G : Measure ℝ := gaussianReal 0 ⟨σ,
    neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩
  have hG : IsProbabilityMeasure G := by
    simpa [G, σ] using (ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0
      ⟨-Real.log c, neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩)
  let : IsProbabilityMeasure G := hG
  let : IsProbabilityMeasure (P.prod G) := inferInstance
  let f := openBallAffineApprox a c R
  let g : ℕ → BoundedContinuousFunction ℂ ℝ := openBallApprox 0 R
  have hfSupport (n : ℕ) : tsupport (f n) ⊆ Metric.closedBall a (c * R) :=
    openBallAffineApprox_tsupport_subset hc n
  have hgSupport (n : ℕ) :=
    openBallApprox_tsupport_subset 0 R n
  have hfzero (n : ℕ) (x : ℂ) (hx : x ∉ Metric.closedBall a (c * R)) :=
    boundedContinuousFunction_eq_zero_off_tsupport_subset _
      _ (hfSupport n) x hx
  have hgzero (n : ℕ) (x : ℂ) (hx : x ∉ Metric.closedBall 0 R) :=
    boundedContinuousFunction_eq_zero_off_tsupport_subset _
      _ (hgSupport n) x hx
  have hfNonneg (n : ℕ) : ∀ x, 0 ≤ f n x := by
    intro x
    exact (openBallApproxFun_bounds 0 R n _).1
  let scaleFactor : ℝ → ℝ := fun w => c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 * σ)
  have hscaleFactor : Measurable scaleFactor := by
    fun_prop
  let targetCutoff : ℕ → Ω → Fin 1 → ℝ := fun n ω _ => ∫ x, f n x ∂M ω
  let sourceCutoff : ℕ → Ω × ℝ → Fin 1 → ℝ := fun n p _ =>
    scaleFactor p.2 * ∫ x, g n x ∂M p.1
  let targetLimit : Ω → Fin 1 → ℝ := fun ω _ =>
    (M ω (Metric.ball a (c * R))).toReal
  let sourceLimit : Ω × ℝ → Fin 1 → ℝ := fun p _ =>
    scaleFactor p.2 * (M p.1 (Metric.ball 0 R)).toReal
  have htargetIntMeas (n : ℕ) := gmc_test_integral_aemeasurable_of_support P X hX γ M hM
      (Metric.closedBall a (c * R)) Metric.isClosed_closedBall.measurableSet
      (by
        intro x hx
        have hx' : ‖x - a‖ ≤ c * R := by
          simpa [dist_eq_norm] using hx
        trans ‖x - a‖ + ‖a‖
        · refine le_of_eq_of_le ?_ (norm_add_le _ _)
          congr 1; abel
        trans c * R + ‖a‖
        · nlinarith
        linarith) (f n) (hfzero n)
  have hsourceIntMeas (n : ℕ) := gmc_test_integral_aemeasurable_of_support P X hX γ M hM
      (Metric.closedBall 0 R) Metric.isClosed_closedBall.measurableSet
      (by
        intro x hx
        refine le_trans ?_ hRsmall.le
        change _ ≤ R at hx
        simpa using hx) (g n) (hgzero n)
  have htargetCutoffMeas (n : ℕ) : AEMeasurable (targetCutoff n) P := by
    apply aemeasurable_pi_iff.2
    intro j
    exact htargetIntMeas n
  have hsourceCutoffMeas (n : ℕ) : AEMeasurable (sourceCutoff n) (P.prod G) := by
    apply aemeasurable_pi_iff.2
    intro j
    have hfst : Measure.map (fun p : Ω × ℝ => p.1) (P.prod G) = P :=
      measurePreserving_fst.map_eq
    have hfactor : AEMeasurable (fun p : Ω × ℝ => scaleFactor p.2) (P.prod G) :=
      hscaleFactor.comp_aemeasurable measurable_snd.aemeasurable
    apply hfactor.mul
    have hbase' : AEMeasurable (fun ω => ∫ x, g n x ∂M ω)
        (Measure.map (fun p : Ω × ℝ => p.1) (P.prod G)) := by
      simpa using hsourceIntMeas n
    exact hbase'.comp_aemeasurable measurable_fst.aemeasurable
  have hsourceLimitMeas : AEMeasurable sourceLimit (P.prod G) := by
    apply aemeasurable_pi_iff.2
    intro j
    have hbase' : AEMeasurable (fun ω => (M ω (Metric.ball 0 R)).toReal)
        (Measure.map (fun p : Ω × ℝ => p.1) (P.prod G)) := by
      rw [measurePreserving_fst.map_eq]
      exact ENNReal.measurable_toReal.comp_aemeasurable (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2
        M hM _ Metric.isOpen_ball.measurableSet)
    exact (hscaleFactor.comp_aemeasurable measurable_snd.aemeasurable).mul (hbase'.comp_aemeasurable measurable_fst.aemeasurable)
  have hsourceProductCoordConv (j : Fin 1) :
      TendstoInMeasure (P.prod G) (fun n p => sourceCutoff n p j) atTop
      (fun p => sourceLimit p j) := by
    refine tendstoInMeasure_mul_snd_of_tendstoInMeasure
      (fun n ω => ∫ x, g n x ∂M ω)
      (fun ω => (M ω _).toReal) scaleFactor hscaleFactor ?_
    have hpoint (ω : Ω) : Tendsto (fun n => ∫ x, g n x ∂M ω) atTop
        (𝓝 (M ω (Metric.ball 0 R)).toReal) := by
      let : IsFiniteMeasure (M ω) := hM.1 ω
      simpa [Measure.real_def, g] using openBallApprox_integral_tendsto 0 R _
    exact tendstoInMeasure_of_tendsto_ae
      (fun n => (hsourceIntMeas n).aestronglyMeasurable)
      (ae_of_all P hpoint)
  have hcutoffLaw (n : ℕ) : Measure.map (targetCutoff n) P =
      Measure.map (sourceCutoff n) (P.prod G) := by
    let fvec : Fin 1 → BoundedContinuousFunction ℂ ℝ := fun _ => f n
    have h := gmc_affine_test_vector_law P X hX γ M hM
      (a := a) (c := c) (R := R) hc hc1 hR hRsmall hTsmall
      fvec (fun _ x => hfNonneg n x) (fun _ => hfSupport n)
    conv at h => rhs; lhs; equals sourceCutoff n =>
      funext p j
      have htest (x : ℂ) := openBallAffineApprox_comp_affine a c R hc.ne' n x
      conv_lhs => arg 2; equals ∫ x, g n x ∂M p.1 =>
        apply integral_congr_ae
        exact ae_of_all _ htest
    simpa [targetCutoff, fvec, sourceCutoff, G, σ] using h
  exact gmc_limit_test_vector_law targetCutoff sourceCutoff targetLimit sourceLimit
    (fun n => htargetCutoffMeas n) (fun n => hsourceCutoffMeas n)
    (by
      apply aemeasurable_pi_iff.2
      intro j
      exact ENNReal.measurable_toReal.comp_aemeasurable (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2
        M hM (Metric.ball a (c * R)) Metric.isOpen_ball.measurableSet)) hsourceLimitMeas hcutoffLaw
    (fun j => (by
      have hpoint (ω : Ω) : Tendsto (fun n => ∫ x, f n x ∂M ω) atTop
          (𝓝 (M ω (Metric.ball a (c * R))).toReal) := by
        let : IsFiniteMeasure (M ω) := hM.1 ω
        simpa [Measure.real_def] using openBallAffineApprox_integral_tendsto hc _
      exact tendstoInMeasure_of_tendsto_ae
        (fun n => (htargetIntMeas n).aestronglyMeasurable)
        (ae_of_all P hpoint))) (fun j => hsourceProductCoordConv j)

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped Distributions _root_.ENNReal _root_.NNReal

/-! Moment transfer through the exact affine open-ball mass law. -/

/-- For a strictly positive finite real base, the extended-real power agrees with the real power.
This remains true for negative exponents, unlike the corresponding statement at zero. -/
private theorem ennreal_ofReal_rpow_of_pos {x p : ℝ} (hx : 0 < x) :
    ENNReal.rpow (ENNReal.ofReal x) p = ENNReal.ofReal (x ^ p) := by
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.rpow_ne_top_of_ne_zero (ne_of_gt (ENNReal.ofReal_pos.mpr hx)) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top).1
  rw [(ENNReal.toReal_rpow _ _).symm, ENNReal.toReal_ofReal hx.le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hx.le p)]

/-- The `p`th moment of the independent Gaussian scaling factor is exactly the power `c^ξ(p)`. -/
theorem gaussianScaleFactor_rpow_integral
    (γ c p : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    ∫⁻ w, ENNReal.rpow
      (ENNReal.ofReal (c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 * (-Real.log c)))) p
      ∂gaussianReal 0 ⟨-Real.log c,
        neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩ =
      ENNReal.ofReal (c ^ (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2)) := by
  let σ := -Real.log c
  let v : ℝ≥0 := ⟨σ, neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩
  let G := gaussianReal 0 v
  let d := c ^ (2 * p) * Real.exp (-γ ^ 2 / 2 * p * σ)
  let t := γ * p
  let scale : ℝ → ℝ := fun w => c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 * σ)
  have hscale (w : ℝ) : 0 < scale w := by positivity
  have hpoint (w : ℝ) : ENNReal.rpow (ENNReal.ofReal (scale w)) p =
      ENNReal.ofReal (d * Real.exp (t * w)) := by
    rw [ennreal_ofReal_rpow_of_pos (hscale w)]
    dsimp [scale, d, t, σ]
    rw [Real.mul_rpow (by positivity) (Real.exp_nonneg _),
      ← Real.rpow_natCast_mul hc.le 2 p,
      ← Real.exp_mul,
      show (γ * w - γ ^ 2 / 2 * (-Real.log c)) * p =
        (-γ ^ 2 / 2 * p * (-Real.log c)) + (γ * p) * w by ring,
      Real.exp_add]
    ring_nf
  have hExpInt : Integrable (fun w => Real.exp (t * w)) G := by
    simpa [G, v, t] using ProbabilityTheory.integrable_exp_mul_gaussianReal
      t
  calc
    _ = ∫⁻ w, ENNReal.ofReal (d * Real.exp (t * w)) ∂G := by
      apply lintegral_congr_ae
      exact ae_of_all G hpoint
    _ = ENNReal.ofReal (∫ w, d * Real.exp (t * w) ∂G) := by
      symm
      refine ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all G fun w => mul_nonneg (by positivity) (Real.exp_nonneg _))
      fun_prop
    _ = ENNReal.ofReal (d * ∫ w, Real.exp (t * w) ∂G) := by
      rw [integral_const_mul]
    _ = ENNReal.ofReal (c ^ (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2)) := by
      conv_lhs => arg 1; arg 2; equals Real.exp (v * t ^ 2 / 2) =>
        simpa [ProbabilityTheory.mgf, G, mul_comm] using congrFun
          (ProbabilityTheory.mgf_fun_id_gaussianReal (μ := 0) (v := v)) t
      rw [Real.rpow_def_of_pos hc, show (v : ℝ) = -Real.log c by rfl]
      dsimp [d, t, v, σ]
      rw [Real.rpow_def_of_pos hc _, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring_nf
    _ = _ := by rfl

/-- Exact scaling of an open-ball moment for every `IsGMCOf` version and every real order. At zero
mass the extended-power convention is retained, in particular zero to a negative power is
infinite. -/
theorem gmc_affine_openBall_moment_scale
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    {a : ℂ} {c R : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hR : 0 < R) (hRsmall : R < 1) (hTsmall : ‖a‖ + c * R < 1)
    (p : ℝ) :
    gmcMassMoment P M (Metric.ball a (c * R)) p =
    ENNReal.ofReal (c ^ (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2)) *
      gmcMassMoment P M (Metric.ball 0 R) p := by
  classical
  let G := gaussianReal 0 ⟨-Real.log c,
    neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩
  let : IsProbabilityMeasure P := hX.1
  let : IsProbabilityMeasure G := by
    simpa [G] using (ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0
      ⟨-Real.log c, neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩)
  let : IsProbabilityMeasure (P.prod G) := inferInstance
  let scaleFactor : ℝ → ℝ := fun w =>
    c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 * (-Real.log c))
  let t : Ω → Fin 1 → ℝ := fun ω _ => (M ω (Metric.ball a (c * R))).toReal
  let s : Ω × ℝ → Fin 1 → ℝ := fun q _ =>
    scaleFactor q.2 * (M q.1 (Metric.ball 0 R)).toReal
  have hLaw := gmc_affine_openBall_mass_law P X hX γ hγ hγ2 M hM
    (a := a) (c := c) (R := R) hc hc1 hR hRsmall hTsmall
  have htCoord := ENNReal.measurable_toReal.comp_aemeasurable
      (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM
        (Metric.ball a (c * R)) Metric.isOpen_ball.measurableSet)
  have hsCoord : AEMeasurable
      (fun q : Ω × ℝ => scaleFactor q.2 * (M q.1 (Metric.ball 0 R)).toReal)
      (P.prod G) := by
    have hbase' : AEMeasurable
        (fun q : Ω × ℝ => (M q.1 (Metric.ball 0 R)).toReal) (P.prod G) := by
      have h' : AEMeasurable (fun ω => (M ω (Metric.ball 0 R)).toReal)
          (Measure.map (fun q : Ω × ℝ => q.1) (P.prod G)) := by
        rw [measurePreserving_fst.map_eq]
        exact ENNReal.measurable_toReal.comp_aemeasurable
          (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM
            _ Metric.isOpen_ball.measurableSet)
      exact h'.comp_aemeasurable measurable_fst.aemeasurable
    have hfactor : AEMeasurable (fun q : Ω × ℝ => scaleFactor q.2) (P.prod G) := by
      have hm : Measurable scaleFactor := by
        fun_prop
      exact hm.comp_aemeasurable measurable_snd.aemeasurable
    exact hfactor.mul hbase'
  let ψ : (Fin 1 → ℝ) → ℝ≥0∞ := fun v => ENNReal.rpow (ENNReal.ofReal (v 0)) p
  have hψ : Measurable ψ := by
    dsimp [ψ]
    fun_prop
  have hmapIntegral :
      (∫⁻ v, ψ v ∂Measure.map t P) =
        ∫⁻ v, ψ v ∂Measure.map s (P.prod G) := by rw [hLaw]
  have hleft : gmcMassMoment P M (Metric.ball a (c * R)) p =
      ∫⁻ v, ψ v ∂Measure.map t P := by
    rw [gmcMassMoment, lintegral_map' hψ.aemeasurable (aemeasurable_pi_iff.2
      (fun j => by assumption))]
    apply lintegral_congr_ae
    filter_upwards with ω
    let : IsFiniteMeasure (M ω) := hM.1 ω
    simp [ψ, t, ENNReal.ofReal_toReal]
  have hright :
      (∫⁻ v, ψ v ∂Measure.map s (P.prod G)) =
        ∫⁻ q, ENNReal.rpow
          (ENNReal.ofReal (scaleFactor q.2 * (M q.1 (Metric.ball 0 R)).toReal)) p
          ∂P.prod G := by
    rw [lintegral_map' hψ.aemeasurable (aemeasurable_pi_iff.2
      (fun j => by assumption))]
  have hfactorMom : AEMeasurable
      (fun w => ENNReal.rpow (ENNReal.ofReal (scaleFactor w)) p) G := by
    have hm : Measurable scaleFactor := by
      fun_prop
    have hfac : AEMeasurable (fun w => ENNReal.ofReal (scaleFactor w)) G :=
      ENNReal.measurable_ofReal.comp_aemeasurable hm.aemeasurable
    exact ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hfac
  have hbaseMom : AEMeasurable
      (fun ω => ENNReal.rpow (M ω (Metric.ball 0 R)) p) P := by
    exact ENNReal.continuous_rpow_const.measurable.comp_aemeasurable (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM
      _ Metric.isOpen_ball.measurableSet)
  have hprod :
      (∫⁻ q, ENNReal.rpow
          (ENNReal.ofReal (scaleFactor q.2 * (M q.1 (Metric.ball 0 R)).toReal)) p
          ∂P.prod G) =
        gmcMassMoment P M (Metric.ball 0 R) p *
          ∫⁻ w, ENNReal.rpow (ENNReal.ofReal (scaleFactor w)) p ∂G := by
    conv_lhs => arg 2; equals (fun q => ENNReal.rpow (M q.1 (Metric.ball 0 R)) p *
      ENNReal.rpow (ENNReal.ofReal (scaleFactor q.2)) p) =>
      funext q
      let : IsFiniteMeasure (M q.1) := hM.1 q.1
      have hmassTop : M q.1 (Metric.ball 0 R) ≠ ∞ := measure_ne_top (M q.1) _
      rw [ENNReal.ofReal_mul' ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hmassTop]
      simpa [mul_comm] using
        (ENNReal.mul_rpow_of_ne_top
          ENNReal.ofReal_ne_top hmassTop p)
    rw [lintegral_prod_mul hbaseMom hfactorMom, gmcMassMoment]
  refine Eq.trans hleft ?_
  refine Eq.trans hmapIntegral ?_
  refine Eq.trans hright ?_
  refine Eq.trans hprod ?_
  rw [gaussianScaleFactor_rpow_integral γ c p hc hc1]
  ac_rfl

/-! Uniform subunit moments of finite-cutoff GMC masses. -/

/-- A finite circle-cutoff GMC mass is measurable as a random variable on every Borel set. -/
theorem regularizedGMC_mass_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ r : ℝ) (A : Set ℂ) (hA : MeasurableSet A) :
    AEMeasurable (fun ω => regularizedGMC P Xc γ r ω A) P := by
  classical
  have : IsProbabilityMeasure P := hX.1
  let V : ℂ → ℝ := fun x => ∫ ω, Xc ω x r ^ 2 ∂P
  let density : Ω × ℂ → ℝ≥0∞ := fun p => ENNReal.ofReal
    (Real.exp (γ * Xc p.1 p.2 r - γ ^ 2 / 2 * V p.2) * normPlus p.2 ^ (-4 : ℝ))
  let q : ℂ → Ω → ℝ := fun x ω => Xc ω x r ^ 2
  have hq : Measurable (Function.uncurry q) := by
    have hbase : Measurable (fun p : ℂ × Ω => Xc p.2 p.1 r) :=
      (hXc.1 r).comp measurable_swap
    change Measurable (fun p : ℂ × Ω => Xc p.2 p.1 r ^ 2)
    have hEq : (fun p : ℂ × Ω => Xc p.2 p.1 r ^ 2) =
        fun p => Xc p.2 p.1 r * Xc p.2 p.1 r := by
      funext p
      ring
    rw [hEq]
    exact hbase.mul hbase
  have hVmeas : Measurable V := by
    exact hq.stronglyMeasurable.integral_prod_right.measurable
  have hfield : Measurable (fun p : Ω × ℂ => Xc p.1 p.2 r) := hXc.1 r
  have hnormPlus : Measurable normPlus := by
    exact measurable_const.max measurable_norm
  have hVprod : Measurable (fun p : Ω × ℂ => V p.2) := hVmeas.comp measurable_snd
  have hnormprod : Measurable (fun p : Ω × ℂ => normPlus p.2) :=
    hnormPlus.comp measurable_snd
  have hdensity : Measurable density := by
    fun_prop
  let G : Ω × ℂ → ℝ≥0∞ := fun p => if p.2 ∈ A then density p else 0
  have hG : Measurable G := by
    exact Measurable.ite (hA.preimage measurable_snd) hdensity measurable_const
  have heq : (fun ω => regularizedGMC P Xc γ r ω A) =
      fun ω => ∫⁻ x, G (ω, x) ∂volume := by
    funext ω
    rw [regularizedGMC, withDensity_apply _ hA, ← lintegral_indicator hA]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ A
    · simp [G, hx, density, V]
    · simp [G, hx]
  exact heq ▸ hG.lintegral_prod_right'.aemeasurable

/-- On a probability space, a finite-cutoff GMC mass has every subunit positive moment bounded
by one plus its deterministic first moment. The bound is uniform in the cutoff. -/
theorem regularizedGMC_subunit_moment_le
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ r : ℝ) (A : Set ℂ) (hA : MeasurableSet A)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫⁻ ω, ENNReal.rpow (regularizedGMC P Xc γ r ω A) p ∂P ≤
      1 + gmcReferenceMeasure A := by
  have : IsProbabilityMeasure P := hX.1
  /- On a probability space, finite first moment implies finite `p`th extended moment for every
`p ∈ [0,1]`, with the explicit bound `1 + E[f]`. -/
  have hsub :
      ∫⁻ ω, (fun ω => regularizedGMC P Xc γ r ω A) ω ^ p ∂P ≤ 1 + ∫⁻ ω, (fun ω => regularizedGMC P Xc γ r ω A) ω ∂P := by
    refine le_of_le_of_eq (lintegral_mono fun ω => ennreal_rpow_le_one_add_of_mem_unitInterval _ hp0 hp1) ?_
    simp
  rw [regularizedGMC_lintegral_eq_reference P X hX Xc hXc γ r A hA] at hsub
  exact hsub

/-! Subunit total-mass moments for arbitrary `IsGMCOf` limits. -/

/-- Every arbitrary `IsGMCOf` limit has finite subunit moments of its total mass. The proof uses
only the weak test-integral convergence in `IsGMCOf`, finite-cutoff intensity, and Fatou. -/
theorem gmc_total_mass_subunit_moment_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫⁻ ω, ENNReal.rpow (M ω Set.univ) p ∂P ≤ 1 + gmcReferenceMeasure Set.univ := by
  obtain ⟨Xc, hXc, hMlim⟩ := hM.2
  let one : BoundedContinuousFunction ℂ ℝ := 1
  let cutoff : ℕ → Ω → ℝ := (fun r ω => ∫ x, one x ∂regularizedGMC P Xc γ r ω) ∘ Nat.cast
  let limit : Ω → ℝ := fun ω => ∫ x, one x ∂M ω
  have hconvReal := (hMlim one).comp tendsto_natCast_atTop_atTop
  have hconv := hconvReal
  have href := gmcReferenceMeasure_univ_ne_top
  have hmass (n : ℕ) :=
    regularizedGMC_mass_aemeasurable P X hX Xc hXc γ n Set.univ MeasurableSet.univ
  have hmean (n : ℕ) :=
    regularizedGMC_lintegral_eq_reference P X hX Xc hXc γ n Set.univ MeasurableSet.univ
  have hcutoffEq (n : ℕ) : ∀ᵐ ω ∂P,
      ENNReal.ofReal (max (cutoff n ω) 0) = regularizedGMC P Xc γ n ω Set.univ := by
    filter_upwards [(by
      apply ae_lt_top' (hmass n)
      exact hmean n ▸ href)] with ω hω
    conv_lhs => arg 1; arg 1; simp [cutoff, one, integral_const, measureReal_def]
    rw [max_eq_left ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω.ne]
  have hcutoffMeas (n : ℕ) : AEMeasurable (cutoff n) P := by
    apply AEMeasurable.congr (hmass n).ennreal_toReal
    filter_upwards with ω
    simp [cutoff, one, integral_const, measureReal_def]
  have hpowerMeas (n : ℕ) : AEMeasurable
      (fun ω => ENNReal.rpow (ENNReal.ofReal (max (cutoff n ω) 0)) p) P := by
    exact (ENNReal.continuous_rpow_const.comp
      (ENNReal.continuous_ofReal.comp
        (continuous_max.comp (continuous_id.prodMk continuous_const)))).measurable.comp_aemeasurable (hcutoffMeas n)
  have hbound (n : ℕ) : ∫⁻ ω,
      ENNReal.rpow (ENNReal.ofReal (max (cutoff n ω) 0)) p ∂P ≤
        1 + gmcReferenceMeasure Set.univ := by
    refine le_of_eq_of_le ?_ (regularizedGMC_subunit_moment_le P X hX Xc hXc γ n Set.univ
      MeasurableSet.univ p hp0 hp1)
    apply lintegral_congr_ae
    filter_upwards [hcutoffEq n] with ω hω
    rw [hω]
  have htarget (ω : Ω) : ENNReal.ofReal (limit ω) = M ω Set.univ := by
    conv_lhs => arg 1; simp [limit, one, integral_const, measureReal_def]
    rw [ENNReal.ofReal_toReal (ne_of_lt (hM.1 ω).measure_univ_lt_top)]
  refine le_of_eq_of_le ?_ (lintegral_ennreal_rpow_le_of_tendstoInMeasure P cutoff limit p
    _ hconv hpowerMeas (by
      filter_upwards with ω
      conv_rhs => simp [limit, one, integral_const, measureReal_def]
      positivity) hbound)
  apply lintegral_congr
  intro ω
  rw [htarget ω]

/-! Subunit moments of arbitrary GMC masses, localized by measure monotonicity. -/

/-- Every measurable or nonmeasurable set mass is bounded in subunit moment by the total mass;
the measure-mono argument is pointwise and does not require measurability of the set evaluation. -/
theorem gmc_mass_subunit_moment_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (O : Set ℂ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    gmcMassMoment P M O p ≤ 1 + gmcReferenceMeasure Set.univ := by
  unfold gmcMassMoment
  refine le_trans ?_ (gmc_total_mass_subunit_moment_bound P X hX γ M hM hp0 hp1)
  apply lintegral_mono
  intro ω
  exact ENNReal.rpow_le_rpow (measure_mono (Set.subset_univ O)) hp0

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Metric _root_.Set Topology
open scoped Distributions

/-! Smooth circle-test approximation within the punctured inversion chart. -/

/-- A compact density supported away from zero admits a smooth mask equal to one on its support
and identically zero near zero. -/
theorem exists_inversion_test_mask {g : ℂ → ℝ} (hcompact : HasCompactSupport g)
    (hU : tsupport g ⊆ inversionChart) :
    ∃ a : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) a ∧
      (∀ x, 0 ≤ a x ∧ a x ≤ 1) ∧
      (∀ x ∈ tsupport g, a x = 1) ∧ tsupport a ⊆ inversionChart := by
  have h0 : 0 ∉ tsupport g := by
    intro h
    have := hU h
    simp [inversionChart] at this
  obtain ⟨δ, hδ, hδK⟩ := Metric.mem_nhds_iff.mp (hcompact.isClosed.isOpen_compl.mem_nhds h0)
  let b : ContDiffBump (0 : ℂ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let a := (1 - b ·)
  have ha : tsupport a ⊆ (ball 0 (δ / 4))ᶜ := by
    apply closure_minimal
    · intro x hx hxball
      exact hx (by simp [a, b.one_of_mem_closedBall (ball_subset_closedBall hxball)])
    · exact isOpen_ball.isClosed_compl
  refine ⟨a, contDiff_const.sub b.contDiff, ?_, ?_, ?_⟩
  · intro x
    exact ⟨sub_nonneg.mpr b.le_one, sub_le_self _ b.nonneg⟩
  · intro x hx
    have hout : x ∉ closedBall 0 (δ / 2) := by
      intro hxball
      exact hδK (closedBall_subset_ball (by linarith) hxball) hx
    simp [a, image_eq_zero_of_notMem_tsupport (b.tsupport_eq ▸ hout)]
  · intro x hx
    change x ≠ 0
    intro hx0
    have := ha hx
    simp [hx0, mem_ball, hδ] at this

/-- The annular circle-density approximants stay within twice the circle radius of its center.
-/
theorem tsupport_circleAnnularDensity_subset_centered (x : ℂ) (r : ℝ) (n : ℕ) :
    tsupport (circleAnnularDensity x r n) ⊆ closedBall x (2 * Real.exp (-r)) := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  have hρ : DOZZ.annularProbabilityDensity n ((Real.exp (-r))⁻¹ • (z - x)) ≠ 0 := by
    intro hzero
    exact hz (by simp only [circleAnnularDensity, hzero, mul_zero])
  have hb := DOZZ.annularProbabilityDensity_radius_bound n _ hρ
  have hn : 1 ≤ (n : ℝ) + 2 := by linarith
  have hi :=
    (one_div_le_one_div_of_le (by norm_num) hn).trans_eq one_div_one
  have hscale : ‖(Real.exp (-r))⁻¹ • (z - x)‖ ≤ 2 := by
    grind
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.exp_pos _))] at hscale
  have hmul := mul_le_mul_of_nonneg_left hscale (Real.exp_pos (-r)).le
  rw [← mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero _), one_mul] at hmul
  simpa [mem_closedBall, dist_eq_norm, mul_comm] using hmul

/-! Removing the origin from smooth circle approximants without changing their energy limit. -/

/-- Planar null changes do not affect the circle energy gap. -/
theorem densityCircleGap_congr_ae (x : ℂ) (r : ℝ) {f g : ℂ → ℝ}
    (h : f =ᵐ[volume] g) : densityCircleGap x r f = densityCircleGap x r g := by
  have he : densityEnergy f f = densityEnergy g g := by
    apply integral_congr_ae
    filter_upwards [((Measure.quasiMeasurePreserving_fst).ae_eq_comp h), ((Measure.quasiMeasurePreserving_snd).ae_eq_comp h)] with p hp hq
    simp only [Function.comp_apply] at hp hq
    rw [hp, hq]
  have hc : (∫ z, f z * ∫ w, gffKernel z w ∂circleMeasure x r) =
      ∫ z, g z * ∫ w, gffKernel z w ∂circleMeasure x r := by
    apply integral_congr_ae
    filter_upwards [h] with z hz
    rw [hz]
  simp [densityCircleGap, he, hc]

/-- A smooth test can be punctured near zero with arbitrarily small circle-energy error. -/
theorem exists_inversionChart_testFn_gap_approx (x : ℂ) (r : ℝ) (f : TestFn)
    {R : ℝ} (hR : 0 < R) (hs : tsupport f ⊆ closedBall 0 R) :
    ∃ q : ℕ → TestFn,
      (∀ n, tsupport (q n) ⊆ inversionChart) ∧
      Tendsto (fun n => circleEnergyGap x r (q n)) atTop (𝓝 (circleEnergyGap x r f)) := by
  let b : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    ⟨1 / (n + 2), 2 / (n + 2), by positivity,
      by bound⟩
  let q : ℕ → TestFn := fun n =>
    ⟨fun z => f z * (1 - b n z), f.contDiff.mul (contDiff_const.sub (b n).contDiff),
      f.hasCompactSupport.mul_right, subset_univ _⟩
  obtain ⟨M, hM⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  let g : ℂ → ℝ := fun z => if z = 0 then 0 else f z
  have hlim : ∀ z, Tendsto (q · z) atTop (𝓝 (g z)) := by
    intro z
    by_cases hz : z = 0
    · subst z
      have hzero n : q n 0 = 0 := by
        change f 0 * (1 - b n 0) = 0
        rw [(b n).one_of_mem_closedBall (by simp [mem_closedBall, b]; positivity)]
        ring
      simpa only [hzero, g, ite_eq_left] using tendsto_const_nhds
    · have ht : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        convert (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp
          (tendsto_add_atTop_nat 2) using 1
        ext n
        simp [Nat.cast_add]
      apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [(ht.eventually (gt_mem_nhds (norm_pos_iff.mpr hz)))] with n hn
      simp [q, g, hz, image_eq_zero_of_notMem_tsupport (by
        rw [(b n).tsupport_eq]
        simpa using hn)]
  have hg : g =ᵐ[volume] f := by
    filter_upwards [volume.ae_ne 0] with z hz
    simp [g, hz]
  refine ⟨q, ?_, ?_⟩
  · intro n
    have hmask : tsupport (1 - b n ·) ⊆
        (ball 0 (1 / (n + 2)))ᶜ := by
      apply closure_minimal _ isOpen_ball.isClosed_compl
      intro z hz hzball
      exact hz (by simp only [(b n).one_of_mem_closedBall (ball_subset_closedBall hzball)]; simp)
    intro z hz
    change z ≠ 0
    intro hz0
    apply hmask (tsupport_mul_subset_right hz)
    simp only [hz0, mem_ball, dist_self]; positivity
  simp_rw [← densityCircleGap_testFn]
  rw [← densityCircleGap_congr_ae x r hg]
  apply tendsto_densityCircleGap_of_common_support x r (fun n => q n) g hR ((norm_nonneg (f 0)).trans (hM 0))
    (fun n => (q n).continuous.measurable)
    (fun n => (subset_tsupport _).trans (tsupport_mul_subset_left.trans hs))
    _ hlim
  intro n z
  erw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (b n).le_one)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (b n).nonneg)).trans
    (hM z)

/-- Every circle, including a circle meeting zero, admits chart-supported smooth tests
with vanishing circle energy gap. -/
theorem exists_testFn_circleEnergyGap_punctured (x : ℂ) (r : ℝ) :
    ∃ f : ℕ → TestFn,
      (∀ n, tsupport (f n) ⊆ inversionChart) ∧
      Tendsto (fun n => circleEnergyGap x r (f n)) atTop (𝓝 0) := by
  obtain ⟨F, hFs, _hFa, hFg⟩ := exists_testFn_circleEnergyGap_tendsto_zero x r
  have hex n := exists_inversionChart_testFn_gap_approx x r _ (by positivity) (hFs n)
  choose Q hQU hQg using hex
  have hchoose n : ∃ m : ℕ,
      |circleEnergyGap x r (Q n m) - circleEnergyGap x r (F n)| <
        1 / (n + 2) := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hQg n) _
      (by positivity : 0 < 1 / ((n : ℝ) + 2))
    exact ⟨N, hN N le_rfl⟩
  choose m hm using hchoose
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    convert (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
      (tendsto_add_atTop_nat 2) using 1
    ext n
    simp [Nat.cast_add]
  refine ⟨fun n => Q n (m n), fun n => hQU n _, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using hFg.sub hε) (by simpa using hFg.add hε)
  · intro n
    have h := (abs_lt.mp (hm n)).1
    simp only [one_div] at h
    linarith
  · intro n
    have h := (abs_lt.mp (hm n)).2
    simp only [one_div] at h
    linarith

/-! Punctured circle approximants with convergence against continuous potentials. -/

/-- Circles compactly inside the punctured chart have smooth local approximants with both
vanishing energy gap and convergence against every continuous potential. -/
theorem exists_inversionChart_circle_weak_approximation (x : ℂ) (r : ℝ)
    (hsmall : 2 * Real.exp (-r) < ‖x‖) :
    ∃ f : ℕ → TestFn,
      (∀ n, tsupport (f n) ⊆ inversionChart) ∧
      Tendsto (fun n => circleEnergyGap x r (f n)) atTop (𝓝 0) ∧
      ∀ k : ℂ → ℝ, Continuous k → Tendsto (fun n => ∫ z, f n z * k z) atTop
        (𝓝 (∫ z, k z ∂circleMeasure x r)) := by
  let R := ‖x‖ + 2 * Real.exp (-r)
  have hR : 0 < R := by positivity
  have hU n : tsupport (circleAnnularDensity x r n) ⊆ inversionChart := by
    intro z hz
    have h := tsupport_circleAnnularDensity_subset_centered x r n hz
    change z ≠ 0
    intro hz0
    have ht := Metric.mem_closedBall.mp h
    simp only [hz0, dist_zero_left] at ht
    linarith
  have hc n :=
    (isCompact_closedBall 0 R).of_isClosed_subset isClosed_closure
      (tsupport_circleAnnularDensity_subset x r n)
  choose a ha hab hag haU using fun n => exists_inversion_test_mask (hc n) (hU n)
  have hex n := exists_testFn_tendsto_densityCircleGap x r _
    (continuous_circleAnnularDensity x r n) hR (tsupport_circleAnnularDensity_subset x r n)
  choose F hFs hFa _hFg using hex
  have hchoose (n : ℕ) : ∃ m : ℕ, 1 / ((m : ℝ) + 2) < 1 / (n + 2) ^ 3 := by
    have ht : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) atTop (𝓝 0) := by
      convert (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
        (tendsto_add_atTop_nat 2) using 1
      ext m
      simp [Nat.cast_add]
    exact (ht.eventually (gt_mem_nhds (by positivity))).exists
  choose m hm using hchoose
  let f : ℕ → TestFn := fun n =>
    ⟨fun z => F n (m n) z * a n z, (F n (m n)).contDiff.mul (ha n),
      (F n (m n)).hasCompactSupport.mul_right, subset_univ _⟩
  have hs n : tsupport (f n) ⊆ closedBall 0 (R + 1) :=
    tsupport_mul_subset_left.trans (hFs n _)
  have he n z : |f n z - circleAnnularDensity x r n z| < 1 / (n + 2) ^ 3 := by
    change |F n (m n) z * a n z - circleAnnularDensity x r n z| < _
    conv_lhs => arg 1; arg 2; equals circleAnnularDensity x r n z * a n z =>
      symm
      by_cases hz : z ∈ tsupport (circleAnnularDensity x r n)
      · rw [hag n z hz, mul_one]
      · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
    rw [← sub_mul, abs_mul, abs_of_nonneg (hab n z).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hab n z).2).trans_lt
      ((hFa n _ z).trans (hm n))
  refine ⟨f, fun n => tsupport_mul_subset_right.trans (haU n),
    tendsto_circleEnergyGap_of_cubic_approx x r f hs he, ?_⟩
  intro k hk
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    convert (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
      (tendsto_add_atTop_nat 2) using 1
    ext n
    simp [Nat.cast_add]
  exact tendsto_integral_testFn_mul_of_circleAnnular_approx x r f
    _ (fun n => by positivity) (by simpa using ht.pow 3)
    (by positivity)
    (fun n => (subset_tsupport _).trans (hs n))
    (fun n => (support_circleAnnularDensity_subset x r n).trans
      (closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one)))
    (fun n z => (he n z).le) k hk

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped Distributions _root_.ENNReal _root_.NNReal

/-! Chart-supported admissible versions obtained directly from arbitrary `IsGMCOf` limits. -/

/-- Restrict an arbitrary weak-limit GMC version to an open chart and express its limit using any
circle-average witness of the field. This makes the second sphere chart available without using the
GMC construction theorem. -/
theorem isGMCOf_restrict_admissible_version
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (U : Set ℂ) (hU : IsOpen U) :
    ∃ N : Ω → Measure ℂ,
      IsAdmissibleGMCVersion P U (fun x => normPlus x ^ (-4 : ℝ))
        (fun ω ε x => Xc ω x (Real.log (1 / ε))) γ N ∧
      (∀ ω, IsFiniteMeasure (N ω)) ∧
      ∀ᵐ ω ∂P, (M ω).restrict U = N ω := by
  classical
  obtain ⟨N, hNmeas, hNfinite, hMN⟩ :=
    equatorGFF_GMC_measurable_version P X hX γ hγ hγ2 M hM
  rcases hM with ⟨_hMfinite, Xc0, hXc0, hMconv⟩
  let Y : Ω → ℝ → ℂ → ℝ := fun ω ε x => Xc ω x (Real.log (1 / ε))
  let Nc : Ω → Measure ℂ := fun ω => (N ω).restrict U
  have hNcmeas : Measurable Nc := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have hEq : (Nc · s) = (N · (s ∩ U)) := by
      funext ω
      exact Measure.restrict_apply hs
    exact hEq ▸ (Measure.measurable_coe (hs.inter hU.measurableSet)).comp hNmeas
  have hNcsupport : ∀ ω, Nc ω Uᶜ = 0 := by
    intro ω
    rw [Measure.restrict_apply (MeasurableSet.compl hU.measurableSet)]
    simp
  have hNccompact : ∀ ω K, IsCompact K → K ⊆ U → Nc ω K < ⊤ := by
    intro ω K hK hKU
    rw [Measure.restrict_apply hK.measurableSet, Set.inter_eq_left.mpr hKU]
    exact lt_of_le_of_lt (measure_mono (Set.subset_univ K))
      (hNfinite ω).measure_univ_lt_top
  have hNcfinite : ∀ ω, IsFiniteMeasure (Nc ω) := by
    intro ω
    apply isFiniteMeasure_restrict.mpr
    exact ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ U))
      (hNfinite ω).measure_univ_lt_top)
  have hcutoffs (f : BoundedContinuousFunction ℂ ℝ)
      (hfcompact : HasCompactSupport f)
      (hfU : tsupport f ⊆ U) (r : ℝ) :
      (fun ω => regularizedLogChaosTestMass P U (fun x => normPlus x ^ (-4 : ℝ))
          Y γ r ω f) =ᵐ[P] fun ω => ∫ x, f x ∂regularizedGMC P Xc γ r ω := by
    have hfzero := boundedContinuousFunction_eq_zero_off_tsupport_subset f U hfU
    have hMass : ∀ ω,
        regularizedLogChaosTestMass P U (fun x => normPlus x ^ (-4 : ℝ))
            Y γ r ω f =
          regularizedLogChaosTestMass P Set.univ (fun x => normPlus x ^ (-4 : ℝ))
            Y γ r ω f := by
      intro ω
      rw [regularizedLogChaosTestMass, regularizedLogChaosTestMass, logRegularizationReference_restrict_of_subset Set.univ U
        (fun x => normPlus x ^ (-4 : ℝ)) hU.measurableSet (Set.subset_univ _)]
      exact integral_restrict_eq_integral_of_zero_on_compl
        _
        U hU.measurableSet
        _
        (fun x hx => by grind)
    filter_upwards [] with ω
    rw [hMass, circleCutoff_testMass_eq_regularizedGMC P X hX Xc hXc γ r
      (f := f)]
  have hconv (f : BoundedContinuousFunction ℂ ℝ)
      (hfcompact : HasCompactSupport f)
      (hfU : tsupport f ⊆ U) :
      TendstoInMeasure P
        (fun r ω => regularizedLogChaosTestMass P U
          (fun x => normPlus x ^ (-4 : ℝ)) Y γ r ω f) atTop
        (fun ω => ∫ x, f x ∂Nc ω) := by
    have hMconv' : TendstoInMeasure P
        (fun r ω => ∫ x, f x ∂regularizedGMC P Xc γ r ω) atTop
        (fun ω => ∫ x, f x ∂M ω) := by
      have hseq (r : ℝ) :
          (fun ω => ∫ x, f x ∂regularizedGMC P Xc γ r ω) =ᵐ[P]
            fun ω => ∫ x, f x ∂regularizedGMC P Xc0 γ r ω := by
        filter_upwards [regularizedGMC_ae_eq_of_circleAverage P X hX Xc Xc0 hXc hXc0 γ r]
          with ω hω
        rw [hω]
      exact TendstoInMeasure.congr (fun r => (hseq r).symm)
        (Filter.Eventually.of_forall fun _ => rfl) (hMconv f)
    have hseq (r : ℝ) := (hcutoffs f hfcompact hfU r).symm
    exact TendstoInMeasure.congr hseq (by
      filter_upwards [hMN] with ω hω
      rw [show Nc ω = (N ω).restrict U by rfl]
      exact hω ▸ (integral_restrict_eq_integral_of_zero_on_compl _ U hU.measurableSet
        f (boundedContinuousFunction_eq_zero_off_tsupport_subset f U hfU)).symm) hMconv'
  refine ⟨Nc, ?_, hNcfinite, ?_⟩
  · refine ⟨hNcmeas, hNcsupport, hNccompact, ?_⟩
    assumption
  · filter_upwards [hMN] with ω hω
    rw [hω]

/-! The exact first-moment scale law rules out an atom at the inversion chart's missing point. -/

/-- Every finite-mass `IsGMCOf` version is almost surely atomless at the origin. The first moment
of a shrinking centered ball is its area scale times the fixed reference-ball first moment. -/
theorem gmc_atomless_at_zero_of_isGMCOf
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) :
    ∀ᵐ ω ∂P, M ω {0} = 0 := by
  let B : ℝ≥0∞ := gmcMassMoment P M (Metric.ball 0 (1 / 2 : ℝ)) 1
  let A : ℝ≥0∞ := ∫⁻ ω, M ω {0} ∂P
  have hBbound : B ≤ 1 + gmcReferenceMeasure Set.univ := gmc_mass_subunit_moment_bound P X hX γ M hM
      _ (by norm_num) (by norm_num)
  have hBtop := lt_of_le_of_lt hBbound (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, gmcReferenceMeasure_univ_ne_top.lt_top⟩)
  have hpoint_le (c : ℝ) (hc : 0 < c) :
      A ≤ gmcMassMoment P M (Metric.ball 0 (c / 2)) 1 := by
    apply lintegral_mono
    intro ω
    have hsubset : ({0} : Set ℂ) ⊆ Metric.ball 0 (c / 2) := by
      intro x hx
      simp only [Set.mem_singleton_iff] at hx
      subst x
      exact Metric.mem_ball_self (show 0 < c / 2 by positivity)
    exact (measure_mono hsubset).trans_eq (ENNReal.rpow_one _).symm
  have hscale (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
      gmcMassMoment P M (Metric.ball 0 (c / 2)) 1 = ENNReal.ofReal (c ^ 2) * B := by
    have h := gmc_affine_openBall_moment_scale P X hX γ hγ hγ2 M hM
      (a := 0) (c := c) (R := (1 / 2 : ℝ)) hc hc1 (by norm_num) (by norm_num)
      (by norm_num; linarith)
      (1 : ℝ)
    conv_lhs => arg 3; rhs; ring
    simpa [B] using h
  have hAleB : A ≤ B := by
    have h := hpoint_le 1 (by norm_num)
    rw [hscale 1 (by norm_num) (by norm_num)] at h
    simpa using h
  have hAtop := lt_of_le_of_lt hAleB hBtop
  have hAeq : A = 0 := by
    by_contra hAne
    have ha := ENNReal.toReal_pos hAne (ne_of_lt hAtop)
    have hb : 0 ≤ B.toReal := ENNReal.toReal_nonneg
    have hab := ENNReal.toReal_mono (ne_of_lt hBtop) hAleB
    let c : ℝ := A.toReal / (2 * (B.toReal + 1))
    have hc : 0 < c := by
      positivity
    have hsmall := hpoint_le c hc
    rw [hscale c hc (by
      dsimp [c]
      have hden : 0 < 2 * (B.toReal + 1) := by positivity
      rw [div_le_one hden]
      linarith)] at hsmall
    have hreal : A.toReal ≤ c ^ 2 * B.toReal := by
      have hmono := ENNReal.toReal_mono (ne_of_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBtop)) hsmall
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg c)] at hmono
      exact hmono
    have hratio : B.toReal / (B.toReal + 1) ≤ 1 := by
      rw [div_le_one (by linarith : 0 < B.toReal + 1)]
      linarith
    have hratio0 : 0 ≤ B.toReal / (B.toReal + 1) := by positivity
    have hcb : c * B.toReal ≤ A.toReal / 2 := by
      rw [show c = A.toReal / (2 * (B.toReal + 1)) by rfl]
      refine le_of_eq_of_le ?_ (mul_le_of_le_one_right (by positivity) hratio)
      field_simp
    have hcSqBase : c ^ 2 ≤ c := by nlinarith
    have hcSq : c ^ 2 * B.toReal ≤ c * B.toReal :=
      mul_le_mul_of_nonneg_right hcSqBase hb
    linarith
  have hzero := hAeq
  have hmassZero :=
    (lintegral_eq_zero_iff' (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM {0}
      (measurableSet_singleton 0))).mp (by assumption)
  assumption

end DOZZ.Proofs

namespace DOZZ.Proofs

open DOZZ.Proofs.CirclePotential MeasureTheory

/-! Continuous extension of the inverse point/source-circle potential across zero. -/

/-- The inverse circle potential in coordinates that are regular at zero. -/
def inversionCirclePotential (y : ℂ) (s : ℝ) (x : ℂ) : ℝ :=
  -Real.log (max ‖1 - x * y‖ (Real.exp (-s) * ‖x‖)) +
    Real.log (normPlus x) + regAvg y s

/-- The clipped argument never vanishes, including at zero. -/
theorem inversionCirclePotential_clip_pos (y : ℂ) (s : ℝ) (x : ℂ) :
    0 < max ‖1 - x * y‖ (Real.exp (-s) * ‖x‖) := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hx)).trans_le (le_max_right _ _)

/-- The inverse point/source-circle potential extends continuously to the whole plane. -/
theorem continuous_inversionCirclePotential (y : ℂ) (s : ℝ) :
    Continuous (inversionCirclePotential y s) := by
  exact ((((continuous_const.sub (continuous_id.mul continuous_const)).norm.max
    (continuous_const.mul continuous_norm)).log (fun x => (inversionCirclePotential_clip_pos y s x).ne')).neg.add
    continuous_log_normPlus).add continuous_const

/-- Away from zero the continuous extension is the literal inverted circle potential. -/
theorem inversionCirclePotential_eq_innerPot (y : ℂ) (s : ℝ) {x : ℂ} (hx : x ≠ 0) :
    inversionCirclePotential y s x = innerPot y s x⁻¹ := by
  have hn := norm_pos_iff.mpr hx
  have hp : 0 < normPlus x := lt_of_lt_of_le one_pos (le_max_left _ _)
  unfold inversionCirclePotential innerPot
  conv_rhs => lhs; lhs; rhs; rhs; equals max ‖1 - x * y‖ (Real.exp (-s) * ‖x‖) / ‖x‖ =>
    conv_lhs => arg 1; equals ‖1 - x * y‖ / ‖x‖ =>
      have hm : x * (x⁻¹ - y) = 1 - x * y := by
        rw [mul_sub, mul_inv_cancel₀ hx]
      have he := congrArg norm hm
      rw [norm_mul] at he
      apply (eq_div_iff hn.ne').mpr
      simpa only [mul_comm] using he
    rw [← max_div_div_right hn.le, mul_div_cancel_right₀ _ hn.ne']
  rw [Real.log_div (inversionCirclePotential_clip_pos y s x).ne' hn.ne',
    normPlus_inv_identity hx, Real.log_div hp.ne' hn.ne']
  ring

end DOZZ.Proofs

namespace DOZZ.Proofs

open DOZZ.Proofs.CirclePotential MeasureTheory _root_.Metric Real _root_.Set

/-! Uniform fine-circle convergence against a fixed source circle on punctured charts. -/

/-- The fixed source-circle potential after inversion is Lipschitz where the two target
points have a common positive lower norm bound. -/
theorem inversion_innerPot_lipschitz_on_norm_lower_bound
    (y : ℂ) (s : ℝ) {u x : ℂ} {m : ℝ} (hm : 0 < m)
    (hu : m ≤ ‖u‖) (hx : m ≤ ‖x‖) :
    |innerPot y s u⁻¹ - innerPot y s x⁻¹| ≤
      ((Real.exp s + 1) / m ^ 2) * ‖u - x‖ := by
  have hlog := abs_log_max_sub_le u⁻¹ x⁻¹ y (Real.exp_pos (-s))
  have hpin := abs_log_normPlus_sub_le u⁻¹ x⁻¹
  have hdist : ‖u⁻¹ - x⁻¹‖ ≤ ‖u - x‖ / m ^ 2 := by
    rw [complexInv_distance_of_ne_zero (norm_pos_iff.mp (hm.trans_le hu)) (norm_pos_iff.mp (hm.trans_le hx))]
    apply div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hm)
    simpa only [pow_two] using mul_le_mul hu hx hm.le (norm_nonneg _)
  conv_lhs => rhs; equals -(Real.log (max ‖u⁻¹ - y‖ (Real.exp (-s))) -
      Real.log (max ‖x⁻¹ - y‖ (Real.exp (-s)))) +
    (Real.log (normPlus u⁻¹) - Real.log (normPlus x⁻¹)) =>
    unfold innerPot
    ring
  trans ‖u⁻¹ - x⁻¹‖ / Real.exp (-s) + ‖u⁻¹ - x⁻¹‖
  · refine le_trans (abs_add_le _ _) ?_
    grind
  refine le_of_eq_of_le (b := (Real.exp s + 1) * ‖u⁻¹ - x⁻¹‖) ?_ ?_
  · rw [Real.exp_neg, div_inv_eq_mul]
    ring
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hdist (by positivity)) ?_
  ring

/-- Fine target circles approach the fixed source-circle potential with an explicit uniform
error. The source center is arbitrary; only the target chart needs a lower norm bound. -/
theorem inversion_circleAverage_fixed_source_error_le
    (y : ℂ) (s : ℝ) {x : ℂ} {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε)
    (hsmall : m + ε ≤ ‖x‖) :
    |circleAverage (innerPot y s ·⁻¹) x ε - innerPot y s x⁻¹| ≤
      ((Real.exp s + 1) / m ^ 2) * ε := by
  have hnorm : ∀ u ∈ sphere x |ε|, m ≤ ‖u‖ := by
    intro u hu
    have hux := hu
    simp [mem_sphere_iff_norm, abs_of_pos hε] at hux
    have ht := norm_sub_le u (u - x)
    rw [sub_sub_cancel, hux] at ht
    linarith only [ht, hsmall]
  apply abs_circleAverage_sub_le ((continuous_innerPot y s).comp_continuousOn
    (continuousOn_inv₀.mono (by
      intro u hu
      exact norm_pos_iff.mp (hm.trans_le (hnorm u hu))))).circleIntegrable'
  intro u hu
  have ht := inversion_innerPot_lipschitz_on_norm_lower_bound y s hm (hnorm u hu) (by linarith)
  have hux := hu
  simp [mem_sphere_iff_norm, abs_of_pos hε] at hux
  simpa [hux] using ht

/-- The transformed fine-circle/source-coarse covariance and the pulled-source covariance
have the same fixed-coarse limit, with error linear in the fine cutoff. -/
theorem inversion_mixed_fixed_coarse_difference_le
    (y : ℂ) (s r : ℝ) {x : ℂ} {m : ℝ} (hm : 0 < m)
    (hsmall : m + Real.exp (-r) ≤ ‖x‖) :
    |circleAverage (fun u => innerPot y s u⁻¹) x (Real.exp (-r)) -
      circleKernel x⁻¹ r y s| ≤
      ((Real.exp s + 1) / m ^ 2 + (Real.exp s + 1)) * Real.exp (-r) := by
  have ho := abs_circleKernel_sub_integral_gffKernel_le x⁻¹ y r s
  rw [CirclePotential.integral_gffKernel_circleMeasure] at ho
  calc
    _ ≤ |circleAverage (fun u => innerPot y s u⁻¹) x (Real.exp (-r)) -
        innerPot y s x⁻¹| + |innerPot y s x⁻¹ - circleKernel x⁻¹ r y s| :=
      abs_sub_le _ _ _
    _ ≤ ((Real.exp s + 1) / m ^ 2) * Real.exp (-r) +
        (Real.exp s + 1) * Real.exp (-r) := by
      rw [abs_sub_comm (innerPot y s x⁻¹)]
      exact add_le_add (inversion_circleAverage_fixed_source_error_le y s hm (Real.exp_pos (-r)) hsmall) ho
    _ = _ := by ring

/-- Fixed-coarse mixed covariance convergence is uniform in both centers when the target
centers have a common positive lower norm bound. -/
theorem inversion_mixed_fixed_coarse_uniform (s : ℝ) {m η : ℝ}
    (hm : 0 < m) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 < ε → ε ≤ δ → ∀ x : ℂ, 2 * m ≤ ‖x‖ → ∀ y : ℂ,
      |circleAverage (innerPot y s ·⁻¹) x ε -
        circleKernel x⁻¹ (Real.log (1 / ε)) y s| < η := by
  let C := (Real.exp s + 1) / m ^ 2 + (Real.exp s + 1)
  have hC : 0 < C := by positivity
  refine ⟨min m (η / (2 * C)), lt_min hm (by positivity), ?_⟩
  intro ε hε hεδ x hx y
  have hexp : Real.exp (-Real.log (1 / ε)) = ε := by
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε]
  have ht := inversion_mixed_fixed_coarse_difference_le y s _ hm (by
    rw [hexp]
    linarith only [(hεδ.trans (min_le_left _ _)), hx])
  rw [hexp] at ht
  have hbound : C * ε ≤ η / 2 := by
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (hεδ.trans (min_le_right _ _)) hC.le) ?_
    field_simp
  linarith

end DOZZ.Proofs

namespace DOZZ.Proofs

open MeasureTheory _root_.ProbabilityTheory
open scoped Distributions _root_.ENNReal _root_.NNReal

/-! Inversion of the reference-measure covariance pairing and its Gaussian laws. -/

/-- Complex inversion, including the convention `0⁻¹ = 0`, is a measurable equivalence. -/
def complexInvMeasurableEquiv : ℂ ≃ᵐ ℂ where
  toFun := fun x => x⁻¹
  invFun := fun x => x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  measurable_toFun := by
    change Measurable (fun x : ℂ => x⁻¹)
    fun_prop
  measurable_invFun := by
    change Measurable (fun x : ℂ => x⁻¹)
    fun_prop

/-- The compactifying reference measure is preserved by the measurable inversion equivalence. -/
theorem complexInvMeasurableEquiv_measurePreserving :
    MeasurePreserving complexInvMeasurableEquiv gmcReferenceMeasure gmcReferenceMeasure :=
  ⟨complexInvMeasurableEquiv.measurable, gmcReferenceMeasure_map_complexInv⟩

/-- Every point is null for the compactifying reference measure. -/
theorem gmcReferenceMeasure_ae_ne (a : ℂ) :
    ∀ᵐ x ∂gmcReferenceMeasure, x ≠ a := by
  change ∀ᵐ x ∂volume.withDensity
    (fun x => ENNReal.ofReal (normPlus x ^ (-4))), x ≠ a
  simp [ae_iff]

/-- Inverting both test weights preserves the reference-measure kernel pairing. No
integrability assumption is needed: measurable equivalences also preserve the default value of
the Bochner integral when a section is not integrable. -/
theorem integral_integral_gffKernel_inversion (f g : ℂ → ℝ) :
    (∫ x, ∫ y, f x⁻¹ * gffKernel x y * g y⁻¹ ∂gmcReferenceMeasure
      ∂gmcReferenceMeasure) =
      ∫ x, ∫ y, f x * gffKernel x y * g y ∂gmcReferenceMeasure
        ∂gmcReferenceMeasure := by
  have hp := complexInvMeasurableEquiv_measurePreserving
  trans ∫ x, ∫ y, f x * gffKernel x⁻¹ y⁻¹ * g y ∂gmcReferenceMeasure
    ∂gmcReferenceMeasure
  · rw [← hp.integral_comp' (fun x =>
      ∫ y, f x⁻¹ * gffKernel x y * g y⁻¹ ∂gmcReferenceMeasure)]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [← hp.integral_comp' (fun y =>
      f (complexInvMeasurableEquiv x)⁻¹ *
        gffKernel (complexInvMeasurableEquiv x) y * g y⁻¹)]
    simp [complexInvMeasurableEquiv]
  apply integral_congr_ae
  filter_upwards [(by
      filter_upwards [gmcReferenceMeasure_ae_ne 0] with x hx
      filter_upwards [gmcReferenceMeasure_ae_ne 0, gmcReferenceMeasure_ae_ne x] with y hy hyx
      exact gffKernel_inv hx hy hyx.symm)] with x hx
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  rw [hy]

/-! Inversion invariance of the covariance of local distribution tests. -/

private theorem referenceDensity_pos (x : ℂ) : 0 < normPlus x ^ (-4 : ℝ) :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _

/-- Lebesgue integration as integration against the compactifying reference measure. -/
theorem integral_volume_eq_integral_gmcReferenceMeasure (f : ℂ → ℝ) :
    (∫ x, f x ∂volume) =
      ∫ x, (normPlus x ^ (-4 : ℝ))⁻¹ * f x ∂gmcReferenceMeasure := by
  rw [← show gmcReferenceMeasure.withDensity (fun x => (refWeight x)⁻¹) = volume by
    apply withDensity_inv_same refWeight_measurable
    · exact ae_of_all _ fun x =>
        (ENNReal.ofReal_pos.mpr (referenceDensity_pos x)).ne'
    · exact ae_of_all _ fun x => ENNReal.ofReal_ne_top, integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun x => (refWeight x)⁻¹) from refWeight_measurable.inv) (ae_of_all _ fun x => ENNReal.inv_lt_top.mpr
      (ENNReal.ofReal_pos.mpr (referenceDensity_pos x))) f]
  congr 1
  funext x
  simp only [refWeight, ENNReal.toReal_inv, ENNReal.toReal_ofReal
    (referenceDensity_pos x).le, smul_eq_mul]

/-- The planar kernel pairing written with reference-measure test weights. -/
theorem volume_gffKernel_pairing_eq_reference (f g : ℂ → ℝ) :
    (∫ x, ∫ y, f x * gffKernel x y * g y ∂volume ∂volume) =
      ∫ x, ∫ y, (f x * (normPlus x ^ (-4 : ℝ))⁻¹) * gffKernel x y *
        (g y * (normPlus y ^ (-4 : ℝ))⁻¹) ∂gmcReferenceMeasure
        ∂gmcReferenceMeasure := by
  rw [integral_volume_eq_integral_gmcReferenceMeasure]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [integral_volume_eq_integral_gmcReferenceMeasure, ← integral_const_mul]
  grind

/-- The Jacobian-adjusted test, normalized by the reference density, is the inverted original
test normalized by that density. -/
theorem inversionTestFunction_reference_weight (f : ℂ → ℝ) {x : ℂ} (hx : x ≠ 0) :
    inversionTestFunction f x * (normPlus x ^ (-4 : ℝ))⁻¹ =
      f x⁻¹ * (normPlus x⁻¹ ^ (-4 : ℝ))⁻¹ := by
  have hn := norm_pos_iff.mpr hx
  have hJ : (‖x‖ ^ 2)⁻¹ ^ 2 = ‖x‖ ^ (-4 : ℝ) := by
    norm_num [Real.rpow_natCast, ← inv_pow, ← pow_mul]
  have hid := normPlus_inv_mul_jacobian hx
  have hp := (referenceDensity_pos x).ne'
  dsimp [inversionTestFunction]
  grind

/-- The covariance form of the equator GFF is invariant on compact tests supported in the
punctured chart. -/
theorem gffCov_inversionTest (f g : TestFn)
    (hf : tsupport f ⊆ inversionChart)
    (hg : tsupport g ⊆ inversionChart) :
    gffCov (inversionTest f hf) (inversionTest g hg) = gffCov f g := by
  simp only [gffCov, volume_gffKernel_pairing_eq_reference]
  refine Eq.trans ?_ (integral_integral_gffKernel_inversion
    (fun x => f x * (normPlus x ^ (-4))⁻¹)
    (fun x => g x * (normPlus x ^ (-4))⁻¹))
  apply integral_congr_ae
  filter_upwards [gmcReferenceMeasure_ae_ne 0] with x hx
  apply integral_congr_ae
  filter_upwards [gmcReferenceMeasure_ae_ne 0] with y hy
  rw [show (inversionTest f hf) x = inversionTestFunction f x by rfl,
    show (inversionTest g hg) y = inversionTestFunction g y by rfl,
    inversionTestFunction_reference_weight f hx,
    inversionTestFunction_reference_weight g hy]

end DOZZ.Proofs
