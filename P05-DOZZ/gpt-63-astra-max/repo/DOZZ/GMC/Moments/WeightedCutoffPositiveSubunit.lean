/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.SharpMoments.WeightedLocalRange

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped BoundedContinuousFunction Distributions _root_.ENNReal _root_.NNReal

/-! Exact affine scaling for open-ball masses of the finite circle-cutoff chaos. -/

/-- The finite-cutoff affine test-vector law passes to open-ball masses. The cutoff radius is
scaled together with the disk, and the common Gaussian shift contributes the same scalar as in
the test-vector identity. -/
theorem regularizedGMC_affine_openBall_mass_law
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ : ℝ) {a : ℂ} {c R r : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hR : 0 < R)
    (hsourceCut : ∀ x : {z : ℂ // z ∈ Metric.closedBall 0 R},
      ‖x.1‖ + Real.exp (-r) ≤ 1)
    (htargetCut : ∀ x : {z : ℂ // z ∈ Metric.closedBall 0 R},
      ‖a + c • x.1‖ + Real.exp (-(r - Real.log c)) ≤ 1)
    (hsourceUnit : ∀ x ∈ Metric.closedBall (0 : ℂ) R, ‖x‖ ≤ 1)
    (htargetUnit : ∀ x ∈ Metric.closedBall a (c * R), ‖x‖ ≤ 1) :
    Measure.map (fun ω : Ω =>
      (regularizedGMC P Xc γ (r - Real.log c) ω (Metric.ball a (c * R))).toReal) P =
    Measure.map (fun q : Ω × ℝ =>
      c ^ 2 * Real.exp (γ * q.2 - γ ^ 2 / 2 * (-Real.log c)) *
        (regularizedGMC P Xc γ r q.1 (Metric.ball 0 R)).toReal)
      (P.prod (gaussianReal 0 ⟨-Real.log c,
        neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩)) := by
  classical
  have hP : IsProbabilityMeasure P := hX.1
  let G : Measure ℝ := gaussianReal 0 ⟨-Real.log c,
    neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩
  have hG : IsProbabilityMeasure G := by
    simpa [G] using (ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0
      ⟨-Real.log c, neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩)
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
  have htargetMeas (n : ℕ) := regularizedGMC_test_integral_aemeasurable P X hX Xc hXc γ
      (r - Real.log c) (Metric.closedBall a (c * R))
      Metric.isClosed_closedBall.measurableSet htargetUnit (f n) (f n).continuous.measurable
      (hfzero n)
  have hsourceMeas (n : ℕ) := regularizedGMC_test_integral_aemeasurable P X hX Xc hXc γ r
      (Metric.closedBall 0 R) Metric.isClosed_closedBall.measurableSet hsourceUnit
      (g n) (g n).continuous.measurable (hgzero n)
  let targetCutoff : ℕ → Ω → Fin 1 → ℝ := fun n ω _ =>
    ∫ x, f n x ∂regularizedGMC P Xc γ (r - Real.log c) ω
  let sourceCutoff : ℕ → Ω × ℝ → Fin 1 → ℝ := fun n q _ =>
    c ^ 2 * Real.exp (γ * q.2 - γ ^ 2 / 2 * (-Real.log c)) *
      ∫ x, g n x ∂regularizedGMC P Xc γ r q.1
  have hsourceCutoffMeas (n : ℕ) : AEMeasurable (sourceCutoff n) (P.prod G) := by
    apply aemeasurable_pi_iff.2
    intro j
    have hfactor : AEMeasurable
        (fun q : Ω × ℝ => c ^ 2 * Real.exp (γ * q.2 - γ ^ 2 / 2 * (-Real.log c)))
        (P.prod G) := by
      fun_prop
    apply hfactor.mul
    have hbase' : AEMeasurable
        (fun ω => ∫ x, g n x ∂regularizedGMC P Xc γ r ω)
        (Measure.map (fun q : Ω × ℝ => q.1) (P.prod G)) := by
      simpa using hsourceMeas n
    exact hbase'.comp_aemeasurable measurable_fst.aemeasurable
  let targetLimit : Ω → Fin 1 → ℝ := fun ω _ =>
    (regularizedGMC P Xc γ (r - Real.log c) ω (Metric.ball a (c * R))).toReal
  let sourceLimit : Ω × ℝ → Fin 1 → ℝ := fun q _ =>
    c ^ 2 * Real.exp (γ * q.2 - γ ^ 2 / 2 * (-Real.log c)) *
      (regularizedGMC P Xc γ r q.1 (Metric.ball 0 R)).toReal
  have htargetLimitMeas : AEMeasurable targetLimit P := by
    apply aemeasurable_pi_iff.2
    intro j
    have hm := regularizedGMC_mass_aemeasurable P X hX Xc hXc γ
      (r - Real.log c) (Metric.ball a (c * R)) Metric.isOpen_ball.measurableSet
    exact ENNReal.measurable_toReal.comp_aemeasurable hm
  have hsourceLimitMeas : AEMeasurable sourceLimit (P.prod G) := by
    apply aemeasurable_pi_iff.2
    intro j
    have hm := regularizedGMC_mass_aemeasurable P X hX Xc hXc γ r
      (Metric.ball 0 R) Metric.isOpen_ball.measurableSet
    have hfactor : AEMeasurable
        (fun q : Ω × ℝ => c ^ 2 * Real.exp
          (γ * q.2 - γ ^ 2 / 2 * (-Real.log c))) (P.prod G) := by
      fun_prop
    apply hfactor.mul
    have h' : AEMeasurable
        (fun ω => (regularizedGMC P Xc γ r ω (Metric.ball 0 R)).toReal)
        (Measure.map (fun q : Ω × ℝ => q.1) (P.prod G)) := by
      rw [measurePreserving_fst.map_eq]
      exact ENNReal.measurable_toReal.comp_aemeasurable hm
    exact h'.comp_aemeasurable measurable_fst.aemeasurable
  have hsourceConvCoord :
      TendstoInMeasure P (fun n ω => ∫ x, g n x ∂regularizedGMC P Xc γ r ω) atTop
        (fun ω => (regularizedGMC P Xc γ r ω (Metric.ball 0 R)).toReal) := by
    have hfinite := regularizedGMC_finite_ae P X hX Xc hXc γ r
    have hpoint (ω : Ω) (hω : IsFiniteMeasure (regularizedGMC P Xc γ r ω)) :
        Tendsto (fun n => ∫ x, g n x ∂regularizedGMC P Xc γ r ω) atTop
          (𝓝 ((regularizedGMC P Xc γ r ω (Metric.ball 0 R)).toReal)) := by
      have hfinite := hω
      simpa [g, Measure.real_def] using openBallApprox_integral_tendsto 0 R
        _
    exact tendstoInMeasure_of_tendsto_ae
      (fun n => (hsourceMeas n).aestronglyMeasurable)
      (hfinite.mono hpoint)
  have hsourceConvCoordProd (j : Fin 1) :
      TendstoInMeasure (P.prod G) (fun n q => sourceCutoff n q j) atTop
        (fun q => sourceLimit q j) := by
    exact tendstoInMeasure_mul_snd_of_tendstoInMeasure
      (fun n ω => ∫ x, g n x ∂regularizedGMC P Xc γ r ω)
      (fun ω => (regularizedGMC P Xc γ r ω (Metric.ball 0 R)).toReal)
      (fun w => c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 * (-Real.log c)))
      (by fun_prop) hsourceConvCoord
  have hcutoffLaw (n : ℕ) : Measure.map (targetCutoff n) P =
      Measure.map (sourceCutoff n) (P.prod G) := by
    let fvec : Fin 1 → BoundedContinuousFunction ℂ ℝ := fun _ => f n
    have h := regularizedGMC_affine_cutoff_test_vector_law P X hX Xc hXc γ
      (a := a) (c := c) (R := R) (r := r) hc hc1 hR hsourceCut htargetCut
      hsourceUnit htargetUnit fvec (fun _ => (by
        intro x
        exact (openBallApproxFun_bounds 0 R n _).1)) (fun _ => hfSupport n)
    conv at h => rhs; lhs; equals sourceCutoff n =>
      funext q j
      have htest (x : ℂ) :=
        openBallAffineApprox_comp_affine a c R hc.ne' n x
      conv_lhs => arg 2; equals ∫ x, g n x ∂regularizedGMC P Xc γ r q.1 =>
        apply integral_congr_ae
        exact ae_of_all _ htest
    simpa [targetCutoff, fvec, G] using h
  have hvecLaw := gmc_limit_test_vector_law targetCutoff sourceCutoff targetLimit sourceLimit
    (fun n => (by
      exact aemeasurable_pi_iff.2 (fun _ => htargetMeas n))) (fun n => hsourceCutoffMeas n)
    htargetLimitMeas hsourceLimitMeas hcutoffLaw
    (fun j => (by
      have hfinite := regularizedGMC_finite_ae P X hX Xc hXc γ (r - Real.log c)
      have hpoint (ω : Ω) (hω : IsFiniteMeasure
          (regularizedGMC P Xc γ (r - Real.log c) ω)) :
          Tendsto (fun n => ∫ x, f n x ∂regularizedGMC P Xc γ (r - Real.log c) ω)
            atTop (𝓝 ((regularizedGMC P Xc γ (r - Real.log c) ω
              (Metric.ball a (c * R))).toReal)) := by
        have hfinite := hω
        simpa [f, Measure.real_def] using openBallAffineApprox_integral_tendsto hc
          _
      exact tendstoInMeasure_of_tendsto_ae
        (fun n => (htargetMeas n).aestronglyMeasurable)
        (hfinite.mono hpoint)))
    (fun j => hsourceConvCoordProd j)
  let eval : (Fin 1 → ℝ) → ℝ := (· 0)
  have heval : Measurable eval := by fun_prop
  have hleft : Measure.map eval (Measure.map targetLimit P) =
      Measure.map (fun ω => targetLimit ω 0) P := by
    rw [AEMeasurable.map_map_of_aemeasurable heval.aemeasurable htargetLimitMeas]
    rw [show eval ∘ targetLimit = (targetLimit · 0) by
      funext ω
      rfl]
  refine Eq.trans hleft.symm ?_
  refine Eq.trans (congrArg _ hvecLaw) ?_
  rw [AEMeasurable.map_map_of_aemeasurable heval.aemeasurable hsourceLimitMeas]
  rw [show eval ∘ sourceLimit = (sourceLimit · 0) by
    funext q
    rfl]

/-- Every real moment of a finite-cutoff open-ball mass obeys the exact affine scaling law. -/
theorem regularizedGMC_affine_openBall_moment_scale
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ : ℝ) {a : ℂ} {c R r : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hR : 0 < R)
    (hsourceCut : ∀ x : {z : ℂ // z ∈ Metric.closedBall 0 R},
      ‖x.1‖ + Real.exp (-r) ≤ 1)
    (htargetCut : ∀ x : {z : ℂ // z ∈ Metric.closedBall 0 R},
      ‖a + c • x.1‖ + Real.exp (-(r - Real.log c)) ≤ 1)
    (hsourceUnit : ∀ x ∈ Metric.closedBall (0 : ℂ) R, ‖x‖ ≤ 1)
    (htargetUnit : ∀ x ∈ Metric.closedBall a (c * R), ‖x‖ ≤ 1)
    (p : ℝ) :
    ∫⁻ ω, ENNReal.rpow
      (regularizedGMC P Xc γ (r - Real.log c) ω (Metric.ball a (c * R))) p ∂P =
      ENNReal.ofReal (c ^ (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2)) *
        ∫⁻ ω, ENNReal.rpow (regularizedGMC P Xc γ r ω (Metric.ball 0 R)) p ∂P := by
  classical
  let G : Measure ℝ := gaussianReal 0 ⟨-Real.log c,
    neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩
  have hG : IsProbabilityMeasure G := by
    simpa [G] using (ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0
      ⟨-Real.log c, neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩)
  have hPG : IsProbabilityMeasure (P.prod G) := by
    let hP : IsProbabilityMeasure P := hX.1
    let hG' := hG
    infer_instance
  let targetMass : Ω → ℝ≥0∞ := fun ω =>
    regularizedGMC P Xc γ (r - Real.log c) ω (Metric.ball a (c * R))
  let sourceMass : Ω → ℝ≥0∞ := fun ω =>
    regularizedGMC P Xc γ r ω (Metric.ball 0 R)
  let targetCoord : Ω → ℝ := fun ω => (targetMass ω).toReal
  let sourceCoord : Ω × ℝ → ℝ := fun q =>
    c ^ 2 * Real.exp (γ * q.2 - γ ^ 2 / 2 * (-Real.log c)) *
      (sourceMass q.1).toReal
  let scaleFactor : ℝ → ℝ := fun w =>
    c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 * (-Real.log c))
  have hsourceMassMeas : AEMeasurable sourceMass P :=
    regularizedGMC_mass_aemeasurable P X hX Xc hXc γ r
      (Metric.ball 0 R) Metric.isOpen_ball.measurableSet
  have htargetCoordMeas : AEMeasurable targetCoord P :=
    ENNReal.measurable_toReal.comp_aemeasurable (regularizedGMC_mass_aemeasurable P X hX Xc hXc γ (r - Real.log c)
      (Metric.ball a (c * R)) Metric.isOpen_ball.measurableSet)
  have hsourceCoordMeas : AEMeasurable sourceCoord (P.prod G) := by
    have hscale : AEMeasurable (fun q : Ω × ℝ => scaleFactor q.2) (P.prod G) := by
      fun_prop
    apply hscale.mul
    have hbase' : AEMeasurable (fun ω => (sourceMass ω).toReal)
        (Measure.map Prod.fst (P.prod G)) := by
      rw [measurePreserving_fst.map_eq]
      exact ENNReal.measurable_toReal.comp_aemeasurable hsourceMassMeas
    exact hbase'.comp_aemeasurable measurable_fst.aemeasurable
  have hmassLaw := regularizedGMC_affine_openBall_mass_law P X hX Xc hXc γ
    (a := a) (c := c) (R := R) (r := r) hc hc1 hR hsourceCut htargetCut
    hsourceUnit htargetUnit
  let ψ : ℝ → ℝ≥0∞ := fun x => ENNReal.rpow (ENNReal.ofReal x) p
  have hψ : Measurable ψ := by dsimp [ψ]; fun_prop
  have htargetFinite := regularizedGMC_finite_ae P X hX Xc hXc γ (r - Real.log c)
  have hsourceFinite := regularizedGMC_finite_ae P X hX Xc hXc γ r
  have hleft : ∫⁻ ω, ENNReal.rpow (targetMass ω) p ∂P =
      ∫⁻ y, ψ y ∂Measure.map targetCoord P := by
    rw [lintegral_map' hψ.aemeasurable htargetCoordMeas]
    apply lintegral_congr_ae
    filter_upwards [htargetFinite] with ω hω
    have hnotTop : targetMass ω ≠ ∞ := by
      let _ := hω
      exact measure_ne_top _ _
    unfold ψ
    rw [ENNReal.ofReal_toReal hnotTop]
  have hright : ∫⁻ y, ψ y ∂Measure.map sourceCoord (P.prod G) =
      ∫⁻ q, ψ (sourceCoord q) ∂P.prod G := by
    rw [lintegral_map' hψ.aemeasurable hsourceCoordMeas]
  have hbaseMomentMeas : AEMeasurable
      (fun ω => ENNReal.rpow (sourceMass ω) p) P :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hsourceMassMeas
  have hfactorMomentMeas : AEMeasurable
      (fun w => ENNReal.rpow (ENNReal.ofReal (scaleFactor w)) p) G := by
    exact (ENNReal.continuous_rpow_const.measurable.comp
      (ENNReal.measurable_ofReal.comp (by fun_prop))).aemeasurable
  have hprod : ∫⁻ q, ψ (sourceCoord q) ∂P.prod G =
      (∫⁻ ω, ENNReal.rpow (sourceMass ω) p ∂P) *
        (∫⁻ w, ENNReal.rpow (ENNReal.ofReal (scaleFactor w)) p ∂G) := by
    rw [← lintegral_prod_mul hbaseMomentMeas hfactorMomentMeas]
    apply lintegral_congr_ae
    filter_upwards [((Measure.quasiMeasurePreserving_fst (μ := P) (ν := G)).ae
      (regularizedGMC_finite_ae P X hX Xc hXc γ r))] with q hq
    have hnotTop : sourceMass q.1 ≠ ∞ := by
      let _ := hq
      exact measure_ne_top _ _
    change ENNReal.rpow
      (ENNReal.ofReal (scaleFactor q.2 * (sourceMass q.1).toReal)) p = _
    rw [ENNReal.ofReal_mul' ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hnotTop]
    simpa [mul_comm] using
      (ENNReal.mul_rpow_of_ne_top
        ENNReal.ofReal_ne_top hnotTop p)
  refine Eq.trans hleft ?_
  rw [hmassLaw]
  refine Eq.trans hright ?_
  refine Eq.trans hprod ?_
  rw [gaussianScaleFactor_rpow_integral γ c p hc hc1]
  ac_rfl

/-- A finite-cutoff ball mass at scales no finer than its cutoff has the exact subunit scaling
bound obtained from the reference half-disk intensity. -/
theorem regularizedGMC_openBall_subunit_scale_bound
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ : ℝ) (z : ℂ) (s δ p : ℝ)
    (hs : 0 < s) (hs1 : s ≤ 1 / 2) (hδ : 0 < δ) (hδs : δ ≤ s)
    (hchart : ‖z‖ + 2 * s ≤ 1) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫⁻ ω, ENNReal.rpow
      (regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z s)) p ∂P ≤
      ENNReal.ofReal ((2 * s) ^
        (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2)) *
        (1 + gmcReferenceMeasure (Metric.ball 0 (1 / 2))) := by
  let c := 2 * s
  let r := Real.log (1 / δ) + Real.log c
  have hc : 0 < c := by positivity
  have hδc : Real.exp (-r) = δ / c := by
    rw [show -r = -Real.log (1 / δ) + -Real.log c by ring, Real.exp_add]
    conv_lhs => lhs; equals δ =>
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      field_simp
    rw [Real.exp_neg, Real.exp_log hc]
    field_simp
  have hsourceCut : ∀ x : {w : ℂ // w ∈ Metric.closedBall 0 (1 / 2)},
      ‖x.1‖ + Real.exp (-r) ≤ 1 := by
    intro x
    have hx : ‖x.1‖ ≤ (1 / 2) := by
      simpa using x.2
    have hδcHalf : δ / c ≤ (1 / 2) := by
      exact (div_le_iff₀ (by positivity)).2 (by linarith)
    linarith
  have htargetCut : ∀ x : {w : ℂ // w ∈ Metric.closedBall 0 (1 / 2)},
      ‖z + c • x.1‖ + Real.exp (-(r - Real.log c)) ≤ 1 := by
    intro x
    have hx : ‖x.1‖ ≤ (1 / 2) := by
      simpa using x.2
    have hnorm : ‖z + c • x.1‖ ≤ ‖z‖ + s := by
      trans ‖z‖ + ‖c • x.1‖
      · exact norm_add_le _ _
      refine le_of_eq_of_le (b := ‖z‖ + c * ‖x.1‖) ?_ ?_
      · simp [abs_of_pos hc]
      refine le_of_le_of_eq (b := ‖z‖ + c * (1 / 2)) ?_ ?_
      · gcongr
      ring
    conv_lhs => rhs; equals δ =>
      have hr : r - Real.log c = Real.log (1 / δ) := by
        ring
      rw [hr, Real.exp_neg, Real.exp_log (by positivity)]
      field_simp
    nlinarith [hchart]
  have hrad : c * (1 / 2) = s := by ring
  have htargetUnit : ∀ x ∈ Metric.closedBall z (c * (1 / 2)), ‖x‖ ≤ 1 := by
    intro x hx
    have hx'' : ‖x - z‖ ≤ s := by
      have hx' : ‖x - z‖ ≤ c * (1 / 2) := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      rw [hrad] at hx'
      exact hx'
    exact le_trans (by
      calc
        ‖x‖ = ‖(x - z) + z‖ := by ring
        _ ≤ ‖x - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ s + ‖z‖ := add_le_add hx'' le_rfl
        _ = ‖z‖ + s := by ring) (by linarith)
  have hscale := regularizedGMC_affine_openBall_moment_scale P X hX Xc hXc γ
    (a := z) (c := c) (R := (1 / 2 : ℝ)) (r := r) hc (by linarith)
    (by norm_num) hsourceCut htargetCut (by
      intro x hx
      have hx' : ‖x‖ ≤ (1 / 2) := by
        simpa using hx
      linarith) htargetUnit p
  rw [show r - Real.log c = Real.log (1 / δ) by
    ring, hrad] at hscale
  have hbase := regularizedGMC_subunit_moment_le P X hX Xc hXc γ r
    (Metric.ball 0 (1 / 2)) Metric.isOpen_ball.measurableSet p hp hp1
  refine le_of_eq_of_le hscale ?_
  gcongr

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set TopologicalSpace Topology
open scoped Distributions _root_.ENNReal _root_.NNReal

/-! Subunit cutoff estimates for the nonsingular (nonpositive-charge) sector. -/

/-- For nonpositive insertion charge, the smoothed weight on a ball is bounded by its outer
scale value. -/
theorem cutoffWeightedGmcBallMass_le_outer_scale
    (μ : Measure ℂ) (γ α : ℝ) (z : ℂ) (R δ : ℝ)
    (hγ : 0 < γ) (hα : α ≤ 0) (hδ : 0 < δ) (hδR : δ ≤ R) :
    (∫⁻ x in Metric.ball z R,
      ENNReal.ofReal ((‖x - z‖ + δ) ^ (-γ * α)) ∂μ) ≤
      ENNReal.ofReal ((2 * R) ^ (-γ * α)) * μ (Metric.ball z R) := by
  let B := Metric.ball z R
  let f := B.indicator
    (fun x => ENNReal.ofReal ((‖x - z‖ + δ) ^ (-γ * α)))
  let g := B.indicator (fun _ => ENNReal.ofReal ((2 * R) ^ (-γ * α)))
  have hk : 0 ≤ -γ * α := by nlinarith
  have hpoint (x : ℂ) : f x ≤ g x := by
    by_cases hx : x ∈ B
    · have hdist := hx
      simp [B, Metric.mem_ball, dist_eq_norm] at hdist
      have htop : ‖x - z‖ + δ ≤ 2 * R := by linarith
      have hpow :=
        Real.rpow_le_rpow (by positivity) htop hk
      simpa [f, g, hx] using ENNReal.ofReal_le_ofReal hpow
    · simp [f, g, hx]
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
  refine le_of_le_of_eq (lintegral_mono hpoint) ?_
  rw [lintegral_indicator_const Metric.isOpen_ball.measurableSet]

/-- For nonpositive insertion charge, any cutoff weighted moment is bounded by an explicit
outer-scale factor times the corresponding unweighted cutoff ball moment. -/
theorem cutoffWeightedGmcBallMoment_le_outer_scale_moment
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ α : ℝ) (hγ : 0 < γ) (hα : α ≤ 0) (z : ℂ) (R δ : ℝ)
    (hδ : 0 < δ) (hδR : δ ≤ R) (p : ℝ) (hp : 0 ≤ p) :
    (∫⁻ ω, ENNReal.rpow
      (cutoffWeightedGmcBallMass P Xc γ α z R δ ω) p ∂P) ≤
      ENNReal.rpow (ENNReal.ofReal ((2 * R) ^ (-γ * α))) p *
        ∫⁻ ω, ENNReal.rpow
          (regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z R)) p ∂P := by
  let c := ENNReal.ofReal ((2 * R) ^ (-γ * α))
  calc
    _ ≤ ∫⁻ ω, ENNReal.rpow
        (c * regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z R)) p ∂P := by
      apply lintegral_mono
      intro ω
      exact ENNReal.rpow_le_rpow
        (cutoffWeightedGmcBallMass_le_outer_scale
          _
          γ α z R δ hγ hα hδ hδR) hp
    _ = ENNReal.rpow c p * ∫⁻ ω, ENNReal.rpow
        (regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z R)) p ∂P := by
      refine Eq.trans ?_ (lintegral_const_mul'' _ (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
        (regularizedGMC_mass_aemeasurable P X hX Xc hXc γ _
          _ Metric.isOpen_ball.measurableSet)))
      apply lintegral_congr
      intro ω
      exact ENNReal.mul_rpow_of_nonneg _ _ hp

/-- The cutoff weighted moment has the expected local scaling for nonpositive charges at every
subunit positive order, provided the ball stays in the exact logarithmic chart. -/
theorem cutoffWeightedGmcBallMoment_le_nonpos_subunit_chart
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (_hγ2 : γ < 2)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (α : ℝ) (hα : α ≤ 0) (z : ℂ) (R δ p : ℝ)
    (hR : 0 < R) (hR1 : R ≤ 1 / 2) (hδ : 0 < δ) (hδR : δ ≤ R)
    (hchart : ‖z‖ + 2 * R ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1) :
    (∫⁻ ω, ENNReal.rpow
      (cutoffWeightedGmcBallMass P Xc γ α z R δ ω) p ∂P) ≤
      ENNReal.rpow (ENNReal.ofReal ((2 * R) ^ (-γ * α))) p *
        (ENNReal.ofReal ((2 * R) ^
          (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2)) *
          (1 + gmcReferenceMeasure (Metric.ball 0 (1 / 2)))) := by
  let c : ℝ≥0∞ := ENNReal.ofReal ((2 * R) ^ (-γ * α))
  have hscale := regularizedGMC_openBall_subunit_scale_bound P X hX Xc hXc γ z R δ p
    hR hR1 hδ hδR hchart hp.le hp1
  trans ∫⁻ ω, ENNReal.rpow
    (c * regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z R)) p ∂P
  · apply lintegral_mono
    intro ω
    exact ENNReal.rpow_le_rpow
      (cutoffWeightedGmcBallMass_le_outer_scale
        _
        γ α z R δ hγ hα hδ hδR) hp.le
  refine le_of_eq_of_le (b := ENNReal.rpow c p * ∫⁻ ω, ENNReal.rpow
    (regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z R)) p ∂P) ?_ ?_
  · calc
      _ = ∫⁻ ω, ENNReal.rpow c p * ENNReal.rpow
            (regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z R)) p ∂P := by
        apply lintegral_congr
        intro ω
        exact ENNReal.mul_rpow_of_nonneg _ _ hp.le
      _ = _ := lintegral_const_mul'' _ (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
        (regularizedGMC_mass_aemeasurable P X hX Xc hXc γ _
          _ Metric.isOpen_ball.measurableSet))
  gcongr

/-! Positive-charge subunit estimates for smoothed local insertion weights. -/

def cutoffDyadicBallRadius (R : ℝ) (n : ℕ) : ℝ :=
  R / (2 : ℝ) ^ n

def cutoffDyadicBallWeight (γ α R : ℝ) (N n : ℕ) : ℝ≥0∞ :=
  if n ≤ N then ENNReal.ofReal
    ((cutoffDyadicBallRadius R (n + 1)) ^ (-γ * α)) else 0

def weightedCutoffMomentScaleExponent (γ α p : ℝ) : ℝ :=
  γ * (Q γ - α) * p - γ ^ 2 * p ^ 2 / 2

def cutoffWeightedPositiveSubunitScaleConstant (γ α p : ℝ) : ℝ≥0∞ :=
  let xi : ℝ := 2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2
  let eta : ℝ := weightedCutoffMomentScaleExponent γ α p
  let q : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) ^ eta)
  let refBase : ℝ≥0∞ := 1 + gmcReferenceMeasure (Metric.ball 0 (1 / 2))
  ENNReal.ofReal (2 ^ xi) * refBase +
    ENNReal.ofReal ((1 / 2 : ℝ) ^ (-γ * α * p) * 2 ^ xi) *
      refBase * (1 - q)⁻¹

private theorem cutoff_dyadic_product_rpow {R e ξ η : ℝ} (hR : 0 < R)
    (hη : e + ξ = η) (n : ℕ) :
    ((R / 2) * (1 / 2) ^ n) ^ e *
      ((2 * R) * (1 / 2) ^ n) ^ ξ =
        ((R / 2) ^ e * (2 * R) ^ ξ) * ((1 / 2) ^ η) ^ n := by
  have hhalf : 0 < (1 / 2 : ℝ) := by norm_num
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul hhalf.le n e,
    ← Real.rpow_natCast_mul hhalf.le n ξ]
  trans ((R / 2) ^ e * (2 * R) ^ ξ) * (1 / 2) ^ (n * e + n * ξ)
  · trans ((R / 2) ^ e * (2 * R) ^ ξ) *
      ((1 / 2) ^ (n * e) * (1 / 2) ^ (n * ξ))
    · ring
    rw [← Real.rpow_add hhalf (n * e) (n * ξ)]
  trans ((R / 2) ^ e * (2 * R) ^ ξ) * (1 / 2) ^ (n * η)
  · grind
  rw [show n * η = η * n by ring,
    Real.rpow_mul_natCast hhalf.le η n]

private theorem cutoff_positive_shell_base_scale {R a ξ η : ℝ} (hR : 0 < R)
    (haξ : a + ξ = η) :
    (R / 2) ^ a * (2 * R) ^ ξ =
      ((1 / 2) ^ a * 2 ^ ξ) * R ^ η := by
  have hR0 := le_of_lt hR
  conv_lhs => lhs; lhs; ring
  rw [Real.mul_rpow hR0 (by norm_num), Real.mul_rpow (by norm_num) hR0]
  rw [← haξ, Real.rpow_add hR a ξ]
  ring

/-- The smoothed positive-charge mass is dominated by its core and finitely many dyadic
annular masses. -/
theorem cutoffWeightedGmcBallMass_le_positive_dyadic_cover
    (μ : Measure ℂ) (γ α : ℝ) (z : ℂ) (R δ : ℝ) (N : ℕ)
    (hγ : 0 < γ) (hα : 0 < α) (hR : 0 < R) (hδ : 0 < δ)
    (hNlo : cutoffDyadicBallRadius R (N + 1) ≤ δ)
    :
    (∫⁻ x in Metric.ball z R,
      ENNReal.ofReal ((‖x - z‖ + δ) ^ (-γ * α)) ∂μ) ≤
      ENNReal.ofReal (δ ^ (-γ * α)) * μ (Metric.ball z δ) +
        ∑' n : ℕ, (if n ≤ N then
          ENNReal.ofReal (cutoffDyadicBallRadius R (n + 1) ^ (-γ * α)) *
            μ (Metric.ball z (cutoffDyadicBallRadius R n)) else 0) := by
  classical
  let B := Metric.ball z R
  let core := Metric.ball z δ
  let f := B.indicator
    (fun x => ENNReal.ofReal ((‖x - z‖ + δ) ^ (-γ * α)))
  let coreTerm := core.indicator
    (fun _ => ENNReal.ofReal (δ ^ (-γ * α)))
  let shellTerm : ℕ → ℂ → ℝ≥0∞ := fun n =>
    (Metric.ball z (cutoffDyadicBallRadius R n)).indicator
      (fun _ => cutoffDyadicBallWeight γ α R N n)
  have hexp : -γ * α < 0 := by linarith only [mul_pos hγ hα]
  have hpoint (x : ℂ) : f x ≤ coreTerm x + ∑' n : ℕ, shellTerm n x := by
    by_cases hx : x ∈ B
    · by_cases hcore : ‖x - z‖ < δ
      · have hxcore : x ∈ core := by
          simpa [core, Metric.mem_ball, dist_eq_norm] using hcore
        have hbase : δ ≤ ‖x - z‖ + δ := by
          bound
        have hweight : ENNReal.ofReal ((‖x - z‖ + δ) ^ (-γ * α)) ≤
            ENNReal.ofReal (δ ^ (-γ * α)) := by
          apply ENNReal.ofReal_le_ofReal
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hbase hexp.le
        have hcoreTerm : coreTerm x = ENNReal.ofReal (δ ^ (-γ * α)) := by
          simp [coreTerm, hxcore]
        simpa [f, hx, hcoreTerm] using hweight.trans (by bound)
      · have hδd := le_of_not_gt hcore
        obtain ⟨n, hlow, hhigh⟩ := exists_dyadic_shell_index (lt_of_lt_of_le hδ hδd) (by simpa [B, Metric.mem_ball, dist_eq_norm] using hx)
        have hnle : n ≤ N := by
          by_contra hn
          have hradius : cutoffDyadicBallRadius R n ≤
              cutoffDyadicBallRadius R (N + 1) := by
            exact div_le_div_of_nonneg_left hR.le (by positivity) (by bound)
          have : ‖x - z‖ < δ := lt_of_lt_of_le hhigh
            (le_trans hradius hNlo)
          exact (not_lt_of_ge hδd) this
        have hball : x ∈ Metric.ball z (cutoffDyadicBallRadius R n) := by
          simpa [cutoffDyadicBallRadius, Metric.mem_ball, dist_eq_norm] using hhigh
        have hlow' : cutoffDyadicBallRadius R (n + 1) ≤ ‖x - z‖ := by
          assumption
        have hbase : cutoffDyadicBallRadius R (n + 1) ≤ ‖x - z‖ + δ := by
          linarith
        have hcoef : cutoffDyadicBallWeight γ α R N n =
            ENNReal.ofReal (cutoffDyadicBallRadius R (n + 1) ^ (-γ * α)) :=
          by simp [cutoffDyadicBallWeight, hnle]
        have hshell : shellTerm n x =
            ENNReal.ofReal (cutoffDyadicBallRadius R (n + 1) ^ (-γ * α)) := by
          simp [shellTerm, hball, hcoef]
        have hsumShell :
            ENNReal.ofReal (cutoffDyadicBallRadius R (n + 1) ^ (-γ * α)) ≤
              coreTerm x + ∑' j : ℕ, shellTerm j x := by
          trans coreTerm x + ENNReal.ofReal
            (cutoffDyadicBallRadius R (n + 1) ^ (-γ * α))
          · refine le_of_eq_of_le (b := 0 + ENNReal.ofReal (cutoffDyadicBallRadius R (n + 1) ^ (-γ * α))) ?_ ?_
            · simp
            exact add_le_add_left bot_le _
          exact hshell.symm ▸ add_le_add_right (ENNReal.le_tsum (f := (shellTerm · x)) n) _
        simpa [f, hx, hshell] using (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by
          dsimp [cutoffDyadicBallRadius]
          positivity) hbase hexp.le)).trans hsumShell
    · have hf : f x = 0 := by simp [f, hx]
      exact hf ▸ bot_le
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
  refine le_of_le_of_eq (lintegral_mono hpoint) ?_
  rw [lintegral_add_left' ((measurable_const.indicator
    Metric.isOpen_ball.measurableSet).aemeasurable)]
  conv_lhs => lhs; rw [lintegral_indicator_const Metric.isOpen_ball.measurableSet]
  rw [lintegral_tsum]
  · apply congrArg (ENNReal.ofReal (δ ^ (-γ * α)) * μ (Metric.ball z δ) + ·)
    apply tsum_congr
    intro n
    rw [lintegral_indicator_const Metric.isOpen_ball.measurableSet]
    simp [cutoffDyadicBallWeight, cutoffDyadicBallRadius]
  · intro n
    exact (measurable_const.indicator Metric.isOpen_ball.measurableSet).aemeasurable

private theorem ennreal_ofReal_rpow_of_pos_cutoff {x p : ℝ} (hx : 0 < x) :
    ENNReal.rpow (ENNReal.ofReal x) p = ENNReal.ofReal (x ^ p) := by
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.rpow_ne_top_of_ne_zero (ne_of_gt (ENNReal.ofReal_pos.mpr hx)) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top).1
  rw [(ENNReal.toReal_rpow _ _).symm, ENNReal.toReal_ofReal hx.le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hx.le p)]

/-- The cutoff weighted moment is bounded by the subunit moments of the core disk and the
finite dyadic shells down to the cutoff scale. -/
theorem cutoffWeightedGmcBallMoment_le_positive_dyadic_moments
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ α : ℝ) (hγ : 0 < γ) (hα : 0 < α) (z : ℂ) (R δ p : ℝ)
    (N : ℕ) (hR : 0 < R) (hδ : 0 < δ)
    (hNlo : cutoffDyadicBallRadius R (N + 1) ≤ δ)
    (hp : 0 < p) (hp1 : p ≤ 1) :
    (∫⁻ ω, ENNReal.rpow
      (cutoffWeightedGmcBallMass P Xc γ α z R δ ω) p ∂P) ≤
      (ENNReal.ofReal (δ ^ (-γ * α))) ^ p *
        (∫⁻ ω, ENNReal.rpow
          (regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z δ)) p ∂P) +
      ∑' n : ℕ, (cutoffDyadicBallWeight γ α R N n) ^ p *
        (∫⁻ ω, ENNReal.rpow
          (regularizedGMC P Xc γ (Real.log (1 / δ)) ω
            (Metric.ball z (cutoffDyadicBallRadius R n))) p ∂P) := by
  classical
  let coreCoeff : ℝ≥0∞ := ENNReal.ofReal (δ ^ (-γ * α))
  let coreMass (ω : Ω) : ℝ≥0∞ :=
    regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z δ)
  let shellMass (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
    regularizedGMC P Xc γ (Real.log (1 / δ)) ω
      (Metric.ball z (cutoffDyadicBallRadius R n))
  let shellCoeff (n : ℕ) := cutoffDyadicBallWeight γ α R N n
  let shellTerm (n : ℕ) (ω : Ω) := shellCoeff n * shellMass n ω
  have hcoreMassMeas : AEMeasurable coreMass P := regularizedGMC_mass_aemeasurable P X hX Xc hXc γ (Real.log (1 / δ))
      (Metric.ball z δ) Metric.isOpen_ball.measurableSet
  have hcorePowMeas : AEMeasurable (fun ω => ENNReal.rpow (coreMass ω) p) P :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hcoreMassMeas
  have hcoreTermMeas : AEMeasurable (coreCoeff * coreMass ·) P :=
    aemeasurable_const.mul hcoreMassMeas
  have hcoreTermPowMeas : AEMeasurable
      (fun ω => ENNReal.rpow (coreCoeff * coreMass ω) p) P :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hcoreTermMeas
  have hshellMassMeas (n : ℕ) : AEMeasurable (shellMass n) P := regularizedGMC_mass_aemeasurable P X hX Xc hXc γ (Real.log (1 / δ))
      (Metric.ball z (cutoffDyadicBallRadius R n)) Metric.isOpen_ball.measurableSet
  have hshellTermPowMeas (n : ℕ) : AEMeasurable
      (fun ω => ENNReal.rpow (shellTerm n ω) p) P := by
    exact ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
      ((aemeasurable_const.mul (hshellMassMeas n)))
  have hpoint (ω : Ω) :
      ENNReal.rpow (cutoffWeightedGmcBallMass P Xc γ α z R δ ω) p ≤
        ENNReal.rpow (coreCoeff * coreMass ω) p +
          ∑' n : ℕ, ENNReal.rpow (shellTerm n ω) p := by
    have hcover := cutoffWeightedGmcBallMass_le_positive_dyadic_cover
      (regularizedGMC P Xc γ (Real.log (1 / δ)) ω)
      γ α z R δ N hγ hα hR hδ hNlo
    refine le_trans ?_ (add_le_add_right
      (ennreal_rpow_tsum_le_tsum_rpow _ hp hp1) _)
    exact le_trans (ENNReal.rpow_le_rpow (by
      simpa [cutoffWeightedGmcBallMass, coreCoeff, coreMass, shellTerm,
        shellCoeff, cutoffDyadicBallWeight, shellMass, mul_comm] using hcover) hp.le) (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1)
  refine le_of_le_of_eq (lintegral_mono hpoint) ?_
  trans (∫⁻ ω, ENNReal.rpow (coreCoeff * coreMass ω) p ∂P) +
    ∑' n : ℕ, ∫⁻ ω, ENNReal.rpow (shellTerm n ω) p ∂P
  · rw [lintegral_add_left' hcoreTermPowMeas, lintegral_tsum]
    · assumption
  congr 1
  · calc
      _ = ∫⁻ ω, coreCoeff ^ p * ENNReal.rpow (coreMass ω) p ∂P := by
        apply lintegral_congr
        intro ω
        exact ENNReal.mul_rpow_of_nonneg _ _ hp.le
      _ = _ := lintegral_const_mul'' _ hcorePowMeas
  · apply tsum_congr
    intro n
    calc
      _ = ∫⁻ ω, shellCoeff n ^ p * ENNReal.rpow (shellMass n ω) p ∂P := by
        apply lintegral_congr
        intro ω
        exact ENNReal.mul_rpow_of_nonneg _ _ hp.le
      _ = _ := lintegral_const_mul'' _ (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
          (hshellMassMeas n))

/-- For positive insertion charge and strict insertion slack, the cutoff weighted moment is
uniformly bounded as the regularization scale tends to zero, at every subunit order. -/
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
      (∫⁻ ω, ENNReal.rpow
        (cutoffWeightedGmcBallMass P Xc γ α z R δ ω) p ∂P) ≤
          cutoffWeightedPositiveSubunitScaleConstant γ α p *
            ENNReal.ofReal (R ^ weightedCutoffMomentScaleExponent γ α p)) := by
  classical
  let xi : ℝ := 2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2
  let eta : ℝ := weightedCutoffMomentScaleExponent γ α p
  let q : ℝ≥0∞ := ENNReal.ofReal ((1 / 2) ^ eta)
  let scale : ℝ≥0∞ := ENNReal.ofReal (R ^ eta)
  let shellConst : ℝ≥0∞ := ENNReal.ofReal
    ((1 / 2) ^ (-γ * α * p) * 2 ^ xi) * scale
  let refBase : ℝ≥0∞ := 1 + gmcReferenceMeasure (Metric.ball 0 (1 / 2))
  let coreConst : ℝ≥0∞ := ENNReal.ofReal (2 ^ xi) * scale * refBase
  let C : ℝ≥0∞ := ENNReal.ofReal (2 ^ xi) * refBase +
    ENNReal.ofReal ((1 / 2) ^ (-γ * α * p) * 2 ^ xi) *
      refBase * (1 - q)⁻¹
  have heta : γ * (Q γ - α) * p - γ ^ 2 * p ^ 2 / 2 = eta := rfl
  have hEtaDyad : -γ * α * p + xi = eta := by
    dsimp [eta, xi, weightedCutoffMomentScaleExponent, Q]
    field_simp [ne_of_gt hγ]
    ring
  have hetaPos : 0 < eta := by
    exact weightedGmcMomentExponent_pos_of_sharp_range hγ hp hpRange
  have hqReal : (1 / 2 : ℝ) ^ eta < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) hetaPos
  have hq : q < 1 := ENNReal.ofReal_lt_one.mpr (by assumption)
  have hden : 1 - q ≠ 0 := by
    intro h
    have hqle : 1 ≤ q := tsub_eq_zero_iff_le.mp h
    exact (not_le_of_gt hq) hqle
  have hgeom : (1 - q)⁻¹ < ⊤ :=
    lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hden)
  have hRefBall : gmcReferenceMeasure (Metric.ball 0 (1 / 2)) ≤
      gmcReferenceMeasure Set.univ :=
    measure_mono (Set.subset_univ _)
  have hRefBallTop : gmcReferenceMeasure (Metric.ball 0 (1 / 2)) < ⊤ :=
    lt_of_le_of_lt hRefBall (lt_top_iff_ne_top.mpr gmcReferenceMeasure_univ_ne_top)
  have hrefBase : refBase < ⊤ := by
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hRefBallTop⟩
  have hscale : scale < ⊤ := by
    exact ENNReal.ofReal_lt_top
  have hcoreConst : coreConst < ⊤ := by
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hscale) hrefBase
  have hshellConst : shellConst < ⊤ := by
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hscale
  have hC : C < ⊤ := by
    exact ENNReal.add_lt_top.mpr ⟨
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hrefBase,
      ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hrefBase) hgeom⟩
  refine ⟨hC, ?_⟩
  intro δ hδ hδR
  obtain ⟨N, hNlo, hNhi⟩ : ∃ N : ℕ,
      cutoffDyadicBallRadius R (N + 1) ≤ δ ∧ δ ≤ cutoffDyadicBallRadius R N := by
    by_cases hδeq : δ = R
    · refine ⟨0, ?_, ?_⟩
      · have hRhalf : R / 2 ≤ R := by
          apply (div_le_iff₀ (by norm_num)).2
          linarith only [hR]
        simpa [cutoffDyadicBallRadius, hδeq] using hRhalf
      · simp [hδeq, cutoffDyadicBallRadius]
    · have hδlt : δ < R := lt_of_le_of_ne hδR hδeq
      obtain ⟨N, hlow, hhigh⟩ := exists_dyadic_shell_index hδ hδlt
      exact ⟨N, hlow, hhigh.le⟩
  let base : ℝ≥0∞ := refBase
  let coreCoeff : ℝ≥0∞ := ENNReal.ofReal (δ ^ (-γ * α))
  let coreMoment : ℝ≥0∞ := ∫⁻ ω,
    ENNReal.rpow (regularizedGMC P Xc γ (Real.log (1 / δ)) ω
      (Metric.ball z δ)) p ∂P
  have hcoreChart : ‖z‖ + 2 * δ ≤ 1 := by linarith
  have hcoreScale := regularizedGMC_openBall_subunit_scale_bound P X hX Xc hXc γ z
    δ δ p hδ (by linarith) hδ le_rfl hcoreChart hp.le hp1
  have hcoreReal : δ ^ (-γ * α * p) * (2 * δ) ^ xi ≤ 2 ^ xi * R ^ eta := by
    have he := hEtaDyad
    have heq : δ ^ (-γ * α * p) * (2 * δ) ^ xi = 2 ^ xi * δ ^ eta := by
      rw [Real.mul_rpow (by norm_num) hδ.le]
      trans 2 ^ xi * (δ ^ (-γ * α * p) * δ ^ xi)
      · ac_rfl
      rw [← Real.rpow_add hδ _ _, he]
    refine le_of_eq_of_le heq ?_
    gcongr
  have hcoreMomentBound : coreCoeff ^ p * coreMoment ≤ coreConst := by
    have hrealNonneg : 0 ≤ δ ^ (-γ * α * p) := Real.rpow_nonneg hδ.le _
    calc
      _ ≤ ENNReal.ofReal (δ ^ (-γ * α * p)) *
          (ENNReal.ofReal ((2 * δ) ^ xi) * base) := by
        rw [show coreCoeff ^ p = ENNReal.ofReal (δ ^ (-γ * α * p)) by
          trans ENNReal.ofReal δ ^ ((-γ * α) * p)
          · simp only [coreCoeff, ← ennreal_ofReal_rpow_of_pos_cutoff hδ]
            exact (ENNReal.rpow_mul _ _ p).symm
          refine Eq.trans (ennreal_ofReal_rpow_of_pos_cutoff hδ) ?_
          congr 1]
        gcongr
      _ = ENNReal.ofReal
          (δ ^ (-γ * α * p) * (2 * δ) ^ xi) * base := by
        rw [ENNReal.ofReal_mul hrealNonneg]
        ac_rfl
      _ ≤ ENNReal.ofReal (2 ^ xi * R ^ eta) * refBase := by
        gcongr
      _ = coreConst := by
        dsimp [base, coreConst, scale]
        rw [← ENNReal.ofReal_mul
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) xi)]
  have htermBound (n : ℕ) :
      (cutoffDyadicBallWeight γ α R N n) ^ p *
        (∫⁻ ω, ENNReal.rpow
          (regularizedGMC P Xc γ (Real.log (1 / δ)) ω
            (Metric.ball z (cutoffDyadicBallRadius R n))) p ∂P) ≤
        shellConst * q ^ n * refBase := by
    by_cases hn : n ≤ N
    · have hpow : (2 : ℝ) ^ n ≤ 2 ^ N := by
        exact pow_le_pow_right₀ (by norm_num) hn
      have hradN : cutoffDyadicBallRadius R N ≤ cutoffDyadicBallRadius R n := by
        exact div_le_div_of_nonneg_left hR.le (by positivity) hpow
      have hδn : δ ≤ cutoffDyadicBallRadius R n := hNhi.trans hradN
      have hRn : cutoffDyadicBallRadius R n ≤ R := by
        apply (div_le_iff₀ (by positivity)).2
        have hpow1 : (1 : ℝ) ≤ 2 ^ n :=
          one_le_pow₀ (by norm_num)
        exact le_mul_of_one_le_right hR.le hpow1
      have hRn1 : cutoffDyadicBallRadius R n ≤ 1 / 2 := hRn.trans hR1
      have hchartn : ‖z‖ + 2 * cutoffDyadicBallRadius R n ≤ 1 := by
        linarith
      have hscale := regularizedGMC_openBall_subunit_scale_bound P X hX Xc hXc γ z
        (cutoffDyadicBallRadius R n) δ p (by
          dsimp [cutoffDyadicBallRadius]
          positivity) hRn1 hδ hδn hchartn hp.le hp1
      have hradpos : 0 < cutoffDyadicBallRadius R (n + 1) := by
        dsimp [cutoffDyadicBallRadius]
        positivity
      have hcoeffpow : cutoffDyadicBallWeight γ α R N n ^ p =
          ENNReal.ofReal
            (cutoffDyadicBallRadius R (n + 1) ^ (-γ * α * p)) := by
        calc
          _ = (ENNReal.ofReal (cutoffDyadicBallRadius R (n + 1) ^ (-γ * α))) ^ p := by
            simp [cutoffDyadicBallWeight, hn]
          _ = ENNReal.rpow (ENNReal.ofReal (cutoffDyadicBallRadius R (n + 1)))
              (-γ * α) ^ p := by
            rw [← ennreal_ofReal_rpow_of_pos_cutoff hradpos]
          _ = ENNReal.rpow (ENNReal.ofReal (cutoffDyadicBallRadius R (n + 1)))
              ((-γ * α) * p) := (ENNReal.rpow_mul _ _ _).symm
          _ = ENNReal.ofReal
              (cutoffDyadicBallRadius R (n + 1) ^ ((-γ * α) * p)) :=
            ennreal_ofReal_rpow_of_pos_cutoff hradpos
          _ = _ := by congr 1
      have hradDecomp : cutoffDyadicBallRadius R (n + 1) =
          (R / 2) * (1 / 2) ^ n := by
        simp only [cutoffDyadicBallRadius, pow_succ, div_pow]
        field_simp
        ring
      have hstep : cutoffDyadicBallRadius R n =
          2 * cutoffDyadicBallRadius R (n + 1) := by
        simp [cutoffDyadicBallRadius, pow_succ]
        field_simp
      have hη : -γ * α * p + xi = eta := by
        exact hEtaDyad
      have hbaseScale := cutoff_positive_shell_base_scale hR hη
      have htermRealNonneg : 0 ≤
          cutoffDyadicBallRadius R (n + 1) ^ (-γ * α * p) :=
        Real.rpow_nonneg (le_of_lt hradpos) _
      calc
        _ ≤ ENNReal.ofReal
            ((cutoffDyadicBallRadius R (n + 1)) ^ (-γ * α * p)) *
              (ENNReal.ofReal ((2 * cutoffDyadicBallRadius R n) ^ xi) * refBase) := by
          rw [hcoeffpow]
          gcongr
        _ = ENNReal.ofReal
              (cutoffDyadicBallRadius R (n + 1) ^ (-γ * α * p) *
                (2 * cutoffDyadicBallRadius R n) ^ xi) * refBase := by
          rw [ENNReal.ofReal_mul htermRealNonneg]
          ac_rfl
        _ = shellConst * q ^ n * refBase := by
          conv_lhs => arg 1; arg 1; equals ((R / 2) ^ (-γ * α * p) * (2 * R) ^ xi) *
            ((1 / 2) ^ eta) ^ n =>
            rw [hradDecomp]
            convert cutoff_dyadic_product_rpow hR hη n using 1
            rw [hstep, hradDecomp]
            ring
          rw [hbaseScale, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
    · simp [cutoffDyadicBallWeight, hn, ENNReal.zero_rpow_of_pos hp]
  have hsumBound :
      (∑' n : ℕ, (cutoffDyadicBallWeight γ α R N n) ^ p *
        (∫⁻ ω, ENNReal.rpow
          (regularizedGMC P Xc γ (Real.log (1 / δ)) ω
            (Metric.ball z (cutoffDyadicBallRadius R n))) p ∂P)) ≤
        shellConst * refBase * (1 - q)⁻¹ := by
    refine le_of_le_of_eq (ENNReal.tsum_le_tsum htermBound) ?_
    calc
      _ = ∑' n : ℕ, (shellConst * refBase) * q ^ n := by
        ac_rfl
      _ = (shellConst * refBase) * ∑' n : ℕ, q ^ n := ENNReal.tsum_mul_left
      _ = _ := by simp
  have hmoment := cutoffWeightedGmcBallMoment_le_positive_dyadic_moments
    P X hX Xc hXc γ α hγ hα z R δ p N hR hδ hNlo hp hp1
  have htotal :
      (∫⁻ ω, ENNReal.rpow
        (cutoffWeightedGmcBallMass P Xc γ α z R δ ω) p ∂P) ≤ C * scale := by
    refine le_trans hmoment ?_
    refine le_of_le_of_eq (add_le_add hcoreMomentBound hsumBound) ?_
    ring
  have hetaScale : eta = γ * (Q γ - α) * p - γ ^ 2 * p ^ 2 / 2 := by
    exact heta.symm
  have htotal' :
      (∫⁻ ω, ENNReal.rpow
        (cutoffWeightedGmcBallMass P Xc γ α z R δ ω) p ∂P) ≤ C *
          ENNReal.ofReal (R ^ (γ * (Q γ - α) * p - γ ^ 2 * p ^ 2 / 2)) := by
    assumption
  assumption

/-! Local finite-cutoff ball moments through the first positive-moment induction step. -/

theorem ennreal_lintegral_rpow_const_mul_root_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (p : ℝ) (hp : 0 < p) (c : ℝ≥0∞) (hc : c < ⊤)
    (f : Ω → ℝ≥0∞) (hf : AEMeasurable f P)
    (hfmom : (∫⁻ ω, ENNReal.rpow (f ω) p ∂P) < ⊤) :
    (∫⁻ ω, ENNReal.rpow (c * f ω) p ∂P) ^ (1 / p) =
      c * (∫⁻ ω, ENNReal.rpow (f ω) p ∂P) ^ (1 / p) := by
  have hp0 := hp.le
  conv_lhs => arg 1; equals c ^ p * ∫⁻ ω, ENNReal.rpow (f ω) p ∂P =>
    refine Eq.trans ?_ (lintegral_const_mul'' _ (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hf))
    apply lintegral_congr
    intro ω
    exact ENNReal.mul_rpow_of_nonneg c _ hp0
  rw [ENNReal.mul_rpow_of_ne_top (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg hp0 hc.ne)).ne hfmom.ne, show (c ^ p) ^ (1 / p) = c by
    rw [← ENNReal.rpow_mul]
    conv_lhs => arg 2; equals 1 => field_simp
    exact ENNReal.rpow_one c]

private theorem ennreal_ofReal_rpow_of_pos_upto_two {x p : ℝ} (hx : 0 < x) :
    ENNReal.rpow (ENNReal.ofReal x) p = ENNReal.ofReal (x ^ p) := by
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.rpow_ne_top_of_ne_zero (ne_of_gt (ENNReal.ofReal_pos.mpr hx)) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top).1
  rw [(ENNReal.toReal_rpow _ _).symm, ENNReal.toReal_ofReal hx.le]
  exact (ENNReal.toReal_ofReal (Real.rpow_nonneg hx.le p)).symm

/-- Extracting a positive real scale from an `ENNReal` moment root. -/
theorem ennreal_root_mul_ofReal_rpow_eq
    (C : ℝ≥0∞) (hC : C < ⊤) (a xi p : ℝ) (ha : 0 < a) (hp : 0 < p) :
    (C * ENNReal.ofReal (a ^ xi)) ^ (1 / p) =
      C ^ (1 / p) * ENNReal.ofReal (a ^ (xi / p)) := by
  trans C ^ (1 / p) * ENNReal.rpow (ENNReal.ofReal (a ^ xi)) (1 / p)
  · exact ENNReal.mul_rpow_of_ne_top hC.ne ENNReal.ofReal_ne_top _
  trans C ^ (1 / p) * ENNReal.ofReal ((a ^ xi) ^ (1 / p))
  · rw [ennreal_ofReal_rpow_of_pos_upto_two (Real.rpow_pos_of_pos ha xi)]
  congr 2
  rw [← Real.rpow_mul ha.le]
  ring

private theorem weighted_cutoff_rpow_exponent_relation (γ α p : ℝ)
    (hγ : 0 < γ) (hp : 0 < p) :
    -γ * α + (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p =
      weightedCutoffMomentScaleExponent γ α p / p := by
  dsimp [weightedCutoffMomentScaleExponent, Q]
  grind

theorem weighted_cutoff_core_rpow_identity
    (γ α p δ : ℝ) (hγ : 0 < γ) (hp : 0 < p) (hδ : 0 < δ) :
    δ ^ (-γ * α) * (δ / (1 / 8)) ^
      ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p) =
      ((1 / 8)⁻¹) ^
        ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p) *
        δ ^ (weightedCutoffMomentScaleExponent γ α p / p) := by
  conv_lhs => arg 2; arg 1; equals δ * (1 / 8 : ℝ)⁻¹ => field_simp
  rw [Real.mul_rpow hδ.le (by positivity)]
  calc
    _ = (δ ^ (-γ * α) * δ ^
          ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p)) *
          ((1 / 8 : ℝ)⁻¹) ^
            ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p) := by ac_rfl
    _ = δ ^ (-γ * α +
          (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p) *
          ((1 / 8)⁻¹) ^
            ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p) := by
      rw [← Real.rpow_add hδ]
    _ = _ := by
      rw [weighted_cutoff_rpow_exponent_relation γ α p hγ hp]
      ring

theorem weighted_cutoff_shell_rpow_identity
    (γ α p R : ℝ) (hγ : 0 < γ) (hp : 0 < p) (hR : 0 < R) (n : ℕ) :
    cutoffDyadicBallRadius R (n + 1) ^ (-γ * α) *
      (cutoffDyadicBallRadius R n / (1 / 8)) ^
        ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p) =
      (2 / (1 / 8)) ^
          ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p) *
        R ^ (weightedCutoffMomentScaleExponent γ α p / p) *
          ((1 / 2) ^ (weightedCutoffMomentScaleExponent γ α p / p)) ^ (n + 1) := by
  let ρ := cutoffDyadicBallRadius R (n + 1)
  have hρ : 0 < ρ := by dsimp [ρ, cutoffDyadicBallRadius]; positivity
  have hstep : cutoffDyadicBallRadius R n = 2 * ρ := by
    simp [ρ, cutoffDyadicBallRadius, pow_succ]
    field_simp
  trans ρ ^ (-γ * α) *
    ((2 / (1 / 8)) ^
      ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p) *
      ρ ^ ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p))
  · conv_lhs => rhs; lhs; equals (2 / (1 / 8)) * ρ =>
      rw [hstep]
      field_simp
    rw [Real.mul_rpow (by positivity) hρ.le]
  trans (2 / (1 / 8)) ^
      ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p) *
    ρ ^ (weightedCutoffMomentScaleExponent γ α p / p)
  · calc
      _ = (2 / (1 / 8 : ℝ)) ^
          ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p) *
          (ρ ^ (-γ * α) * ρ ^
            ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p)) := by ac_rfl
      _ = (2 / (1 / 8)) ^
          ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p) *
          ρ ^ (-γ * α +
            (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p) := by
        rw [← Real.rpow_add hρ]
      _ = _ := by rw [weighted_cutoff_rpow_exponent_relation γ α p hγ hp]
  trans (2 / (1 / 8)) ^
      ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p) *
    (R ^ (weightedCutoffMomentScaleExponent γ α p / p) *
      ((1 / 2) ^ (weightedCutoffMomentScaleExponent γ α p / p)) ^ (n + 1))
  · rw [show ρ = R * (1 / 2) ^ (n + 1) by
      dsimp [ρ, cutoffDyadicBallRadius]
      conv_rhs => rhs; lhs; equals 2⁻¹ => norm_num
      rw [inv_pow]
      field_simp,
      Real.mul_rpow hR.le (by positivity)]
    have hhalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
    rw [← Real.rpow_natCast_mul hhalf (n + 1)
        (weightedCutoffMomentScaleExponent γ α p / p)]
    conv_lhs => arg 2; arg 2; arg 2; equals (weightedCutoffMomentScaleExponent γ α p / p) * (n + 1 : ℕ) =>
      ring
    rw [Real.rpow_mul_natCast hhalf]
  ring

/-- For `p ≥ 1`, the positive-charge cutoff moment is bounded by the finite sum of the `Lᵖ`
sizes of its core and dyadic shell masses. This is the form used with the first induction-step
ball bound to sum the shells uniformly in the cutoff. -/
theorem cutoffWeightedGmcBallMoment_positive_lp_shell_bound
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ α : ℝ) (hγ : 0 < γ) (hα : 0 < α) (z : ℂ) (R δ p : ℝ)
    (N : ℕ) (hR : 0 < R) (hδ : 0 < δ)
    (hNlo : cutoffDyadicBallRadius R (N + 1) ≤ δ)
    (hp : 1 ≤ p) :
    (∫⁻ ω, ENNReal.rpow (cutoffWeightedGmcBallMass P Xc γ α z R δ ω) p ∂P) ^
        (1 / p) ≤
      (∫⁻ ω, (ENNReal.ofReal (δ ^ (-γ * α)) *
        regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z δ)) ^ p ∂P) ^
          (1 / p) +
      ∑ n ∈ Finset.range (N + 1),
        (∫⁻ ω, (cutoffDyadicBallWeight γ α R N n *
          regularizedGMC P Xc γ (Real.log (1 / δ)) ω
            (Metric.ball z (cutoffDyadicBallRadius R n))) ^ p ∂P) ^ (1 / p) := by
  classical
  let core : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (δ ^ (-γ * α)) *
    regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z δ)
  let shell : ℕ → Ω → ℝ≥0∞ := fun n ω => cutoffDyadicBallWeight γ α R N n *
    regularizedGMC P Xc γ (Real.log (1 / δ)) ω
      (Metric.ball z (cutoffDyadicBallRadius R n))
  let term : Option ℕ → Ω → ℝ≥0∞ := fun i ω =>
    match i with
    | none => core ω
    | some n => shell n ω
  let indices :=
    insert none ((Finset.range (N + 1)).image some)
  have hcoreMeas : AEMeasurable core P := by
    exact aemeasurable_const.mul (regularizedGMC_mass_aemeasurable P X hX Xc hXc γ
      _ _ Metric.isOpen_ball.measurableSet)
  have hshellMeas (n : ℕ) : AEMeasurable (shell n) P := by
    exact aemeasurable_const.mul (regularizedGMC_mass_aemeasurable P X hX Xc hXc γ
      _ _
      Metric.isOpen_ball.measurableSet)
  have htsum (ω : Ω) :
      (∑' n : ℕ, if n ≤ N then
        ENNReal.ofReal ((cutoffDyadicBallRadius R (n + 1)) ^ (-γ * α)) *
          regularizedGMC P Xc γ (Real.log (1 / δ)) ω
            (Metric.ball z (cutoffDyadicBallRadius R n)) else 0) =
        ∑ n ∈ Finset.range (N + 1), shell n ω := by
    rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · apply Finset.sum_congr rfl
      intro n hn
      have hnle : n ≤ N := by
        have : n < N + 1 := Finset.mem_range.mp hn
        omega
      simp [shell, cutoffDyadicBallWeight, hnle]
    · intro n hn
      grind
  have hsum : ∀ ω, ∑ i ∈ indices, term i ω =
      core ω + ∑ n ∈ Finset.range (N + 1), shell n ω := by
    intro ω
    simp [indices, term, core, shell, Finset.sum_image]
  have hpoint (ω : Ω) :
      ENNReal.rpow (cutoffWeightedGmcBallMass P Xc γ α z R δ ω) p ≤
        ENNReal.rpow (∑ i ∈ indices, term i ω) p := by
    rw [hsum]
    exact ENNReal.rpow_le_rpow (by
      change (∫⁻ x in Metric.ball z R,
        ENNReal.ofReal ((‖x - z‖ + δ) ^ (-γ * α)) ∂
          regularizedGMC P Xc γ (Real.log (1 / δ)) ω) ≤ _
      have h := cutoffWeightedGmcBallMass_le_positive_dyadic_cover
        (regularizedGMC P Xc γ (Real.log (1 / δ)) ω) γ α z R δ N
        hγ hα hR hδ hNlo
      rw [htsum ω] at h
      simpa [core, shell, cutoffDyadicBallWeight] using h) (le_trans zero_le_one hp)
  trans (∫⁻ ω, ENNReal.rpow (∑ i ∈ indices, term i ω) p ∂P) ^ (1 / p)
  · apply ENNReal.rpow_le_rpow
    · exact lintegral_mono hpoint
    · positivity
  refine le_of_le_of_eq (ennreal_lintegral_rpow_finset_sum_root_le indices term p hp ?_) ?_
  · intro i hi
    cases i with
    | none => exact hcoreMeas
    | some n => fun_prop
  simp [indices, term, Finset.sum_image, core, shell]

/-- The scale-free dyadic shell coefficient for a positive insertion, with a chosen uniform
annular exponent margin. -/
def cutoffWeightedPositiveScaleRootBoundConstant
    (A : ℝ≥0∞) (γ p ε : ℝ) : ℝ≥0∞ :=
  A * (ENNReal.ofReal (((1 / 8 : ℝ)⁻¹) ^
      ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p)) +
    ENNReal.ofReal ((2 / (1 / 8 : ℝ)) ^
      ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p)) *
      ENNReal.ofReal ((1 / 2 : ℝ) ^ ε) *
      (1 - ENNReal.ofReal ((1 / 2 : ℝ) ^ ε))⁻¹)

/-! Expected cutoff scaling for every insertion charge at subunit positive orders. -/

private theorem ennreal_ofReal_rpow_of_pos_scale {x p : ℝ} (hx : 0 < x) :
    ENNReal.rpow (ENNReal.ofReal x) p = ENNReal.ofReal (x ^ p) := by
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.rpow_ne_top_of_ne_zero (ne_of_gt (ENNReal.ofReal_pos.mpr hx)) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top).1
  rw [(ENNReal.toReal_rpow _ _).symm, ENNReal.toReal_ofReal hx.le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hx.le p)]

/-! Compact-parameter uniformity for positive-charge subunit cutoff moments. -/

private theorem compact_real_nonneg_upper_bound {ι : Type*} [TopologicalSpace ι]
    {T : Set ι} (hT : IsCompact T) (f : ι → ℝ) (hf : ContinuousOn f T) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ T, f t ≤ A := by
  rcases T.eq_empty_or_nonempty with hEmpty | hNonempty
  · refine ⟨0, le_rfl, ?_⟩
    simp [hEmpty]
  · obtain ⟨t, ht, hmax⟩ := hT.exists_isMaxOn hNonempty hf
    refine ⟨max 0 (f t), le_max_left _ _, ?_⟩
    intro s hs
    bound

/-- The all-charge subunit cutoff bound remains uniform when `γ` and the admissible `(α,p)`
parameters range over compact sets. The same constant works for every chart-contained center and
subunit radius. -/
theorem cutoffWeightedGmcBallMoment_subunit_compact_gamma_parameters_chart
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Γ : Set ℝ) (hΓ : IsCompact Γ) (hΓ2 : Γ ⊆ Set.Ioo (0 : ℝ) 2)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (T : Set (ℝ × ℝ)) (hT : IsCompact T)
    (hTadm : ∀ γ ∈ Γ, ∀ t ∈ T, 0 < t.2 ∧ t.2 ≤ 1 ∧
      t.2 < min (4 / γ ^ 2) (2 / γ * (Q γ - t.1)))
    : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ z : ℂ, ∀ R : ℝ, 0 < R → R ≤ 1 / 2 →
      ‖z‖ + 2 * R ≤ 1 → ∀ γ ∈ Γ, ∀ t ∈ T, ∀ δ : ℝ, 0 < δ → δ ≤ R →
        (∫⁻ ω, ENNReal.rpow
          (cutoffWeightedGmcBallMass P Xc γ t.1 z R δ ω) t.2 ∂P) ≤
          C * ENNReal.ofReal
            (R ^ weightedCutoffMomentScaleExponent γ t.1 t.2) := by
  let U : Set (ℝ × (ℝ × ℝ)) := Γ ×ˢ T
  have hU : IsCompact U := hΓ.prod hT
  have hγpos (g : ℝ) (hg : g ∈ Γ) : 0 < g := (hΓ2 hg).1
  have hQcont : ContinuousOn (fun g : ℝ => Q g) Γ := by
    apply ContinuousOn.add
    · exact continuousOn_const.div continuousOn_id (fun g hg => (hγpos g hg).ne')
    · fun_prop
  let eta : ℝ × (ℝ × ℝ) → ℝ := fun u =>
    weightedCutoffMomentScaleExponent u.1 u.2.1 u.2.2
  have hQcomp : ContinuousOn (Q ·.1) U :=
    hQcont.comp continuousOn_fst (fun u hu => hu.1)
  have hetaCont : ContinuousOn eta U := by
    dsimp [eta, weightedCutoffMomentScaleExponent]
    fun_prop
  obtain ⟨ε, hε, hεlower⟩ := hU.exists_forall_le' hetaCont (by
    intro u hu
    have hadm := hTadm _ hu.1 _ hu.2
    exact weightedGmcMomentExponent_pos_of_sharp_range (hγpos _ hu.1)
      hadm.1 hadm.2.2)
  let xi : ℝ × (ℝ × ℝ) → ℝ := fun u =>
    2 * u.2.2 + u.1 ^ 2 * u.2.2 / 2 - u.1 ^ 2 * u.2.2 ^ 2 / 2
  let coreCoef : ℝ × (ℝ × ℝ) → ℝ := fun u => max (2 ^ xi u) (2 ^ eta u)
  let shellCoef : ℝ × (ℝ × ℝ) → ℝ := fun u =>
    (1 / 2) ^ (-u.1 * u.2.1 * u.2.2) * 2 ^ xi u
  have hxiCont : Continuous xi := by
    fun_prop
  have hpowXiCont :=
    (Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).comp hxiCont
  have hpowEtaCont :=
    (Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).continuousOn.comp
      hetaCont (by intro u hu; exact Set.mem_univ _)
  have hhalfExpCont : Continuous (fun u : ℝ × (ℝ × ℝ) =>
      -u.1 * u.2.1 * u.2.2) := by fun_prop
  obtain ⟨A, hA, hAupper⟩ := compact_real_nonneg_upper_bound hU coreCoef (continuous_max.continuousOn.comp (hpowXiCont.continuousOn.prodMk hpowEtaCont) (by
    intro u hu
    exact Set.mem_univ _))
  obtain ⟨B, hB, hBupper⟩ :=
    compact_real_nonneg_upper_bound hU shellCoef (((Real.continuous_const_rpow (by norm_num)).comp hhalfExpCont).mul hpowXiCont).continuousOn
  let q0Real := (1 / 2 : ℝ) ^ ε
  let q0 := ENNReal.ofReal q0Real
  let refBase := 1 + gmcReferenceMeasure (Metric.ball 0 (1 / 2))
  let C := ENNReal.ofReal A * refBase +
    ENNReal.ofReal B * refBase * (1 - q0)⁻¹
  have hq0Real : q0Real < 1 := by
    exact Real.rpow_lt_one (by norm_num) (by norm_num) hε
  have hq0 : q0 < 1 := ENNReal.ofReal_lt_one.mpr (by assumption)
  have hden0 : 1 - q0 ≠ 0 := by
    intro h
    exact (not_le_of_gt hq0) (tsub_eq_zero_iff_le.mp h)
  have hRefTop : refBase < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.one_lt_top,
      lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (lt_top_iff_ne_top.mpr gmcReferenceMeasure_univ_ne_top)⟩
  have hgeom_bound (u : ℝ × (ℝ × ℝ)) (hu : u ∈ U) :
      (1 - ENNReal.ofReal ((1 / 2) ^ eta u))⁻¹ ≤ (1 - q0)⁻¹ := by
    apply ENNReal.inv_le_inv'
    exact tsub_le_tsub_left (by
      apply ENNReal.ofReal_le_ofReal
      exact Real.rpow_le_rpow_of_exponent_ge
        (by norm_num) (by norm_num)
        (hεlower u hu)) 1
  refine ⟨C, (ENNReal.add_lt_top.mpr ⟨
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hRefTop,
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hRefTop) (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hden0))⟩), ?_⟩
  intro z R hR hR1 hchart g hg t ht δ hδ hδR
  let u := (g, t)
  have hu : u ∈ U := ⟨hg, ht⟩
  have hadm := hTadm g hg t ht
  have hcoefPos (hαpos : 0 < t.1) :
      cutoffWeightedPositiveSubunitScaleConstant g t.1 t.2 ≤ C := by
    dsimp [cutoffWeightedPositiveSubunitScaleConstant, weightedCutoffMomentScaleExponent,
      xi, eta, shellCoef, coreCoef, refBase, q0, q0Real]
    have hcore :=
      ENNReal.ofReal_le_ofReal (le_trans (le_max_left _ _) (hAupper u hu))
    have hgeom : (1 - ENNReal.ofReal ((1 / 2) ^ eta u))⁻¹ ≤ (1 - q0)⁻¹ := by
      bound
    apply add_le_add
    · gcongr
    · trans (ENNReal.ofReal B * refBase) *
        (1 - ENNReal.ofReal ((1 / 2) ^ eta u))⁻¹
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hBupper u hu)) (by positivity)) (by positivity)
      gcongr
  have hcoefNeg : ENNReal.ofReal (2 ^ eta u) * refBase ≤ C := by
    exact le_trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_trans (le_max_right _ _) (hAupper u hu))) (by positivity)) (le_add_of_nonneg_right (by positivity))
  by_cases hα : t.1 ≤ 0
  · have hneg :
        (∫⁻ ω, ENNReal.rpow
          (cutoffWeightedGmcBallMass P Xc g t.1 z R δ ω) t.2 ∂P) ≤
            ENNReal.ofReal (2 ^ weightedCutoffMomentScaleExponent g t.1 t.2) *
              (1 + gmcReferenceMeasure (Metric.ball 0 (1 / 2))) *
              ENNReal.ofReal (R ^ weightedCutoffMomentScaleExponent g t.1 t.2) := by
      /- Explicit scale constant in the nonsingular sector, for use in compact parameter families. -/
      let ξ := 2 * t.2 + g ^ 2 * t.2 / 2 - g ^ 2 * t.2 ^ 2 / 2
      let η := weightedCutoffMomentScaleExponent g t.1 t.2
      let base := 1 + gmcReferenceMeasure (Metric.ball 0 (1 / 2))
      let s := 2 * R
      have hs : 0 < s := by positivity
      have hη : -g * t.1 * t.2 + ξ = η := by
        dsimp [η, ξ, weightedCutoffMomentScaleExponent, Q]
        field_simp [ne_of_gt (hγpos g hg)]
        ring
      have hsub := cutoffWeightedGmcBallMoment_le_nonpos_subunit_chart
        P X hX g (hγpos g hg) (hΓ2 hg).2 Xc hXc t.1 hα z R δ t.2 hR hR1 hδ hδR hchart hadm.1 hadm.2.1
      calc
        _ ≤ ENNReal.rpow (ENNReal.ofReal (s ^ (-g * t.1))) t.2 *
            (ENNReal.ofReal (s ^ ξ) * base) := by
          assumption
        _ = ENNReal.ofReal (s ^ η) * base := by
          conv_lhs => arg 1; equals ENNReal.ofReal (s ^ (-g * t.1 * t.2)) =>
            rw [← ennreal_ofReal_rpow_of_pos_scale hs]
            exact Eq.trans (ENNReal.rpow_mul _ _ _).symm (ennreal_ofReal_rpow_of_pos_scale hs)
          calc
            _ = (ENNReal.ofReal (s ^ (-g * t.1 * t.2)) * ENNReal.ofReal (s ^ ξ)) * base := by
              ac_rfl
            _ = ENNReal.ofReal (s ^ (-g * t.1 * t.2) * s ^ ξ) * base := by
              rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt hs) (-g * t.1 * t.2))]
            _ = _ := by conv_lhs => arg 1; arg 1; equals s ^ η =>
                          rw [← Real.rpow_add hs]
                          congr 1
        _ = ENNReal.ofReal (2 ^ η) * base * ENNReal.ofReal (R ^ η) := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le, ENNReal.ofReal_mul
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) η)]
          ac_rfl
        _ = _ := by rfl
    trans ENNReal.ofReal (2 ^ eta u) * refBase *
      ENNReal.ofReal (R ^ eta u)
    · assumption
    gcongr
  · have hαpos : 0 < t.1 := lt_of_not_ge hα
    obtain ⟨_, hformula⟩ := cutoffWeightedGmcBallMoment_positive_subunit_scale_formula
      P X hX Xc hXc g _ (hγpos g hg) hαpos z R _ hR hR1 hchart
        hadm.1 hadm.2.1 hadm.2.2
    exact le_trans (hformula δ hδ hδR) (mul_le_mul_of_nonneg_right (hcoefPos hαpos) (by positivity))

/-- The three-root DKRV moment on the full extended Seiberg domain. -/
theorem _root_.DOZZ.equatorGFF_extendedSeiberg_rho_moment
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (α₁ α₂ α₃ : ℝ)
    (hα : ExtendedSeiberg3 γ α₁ α₂ α₃) :
    0 < (∫⁻ ω,
      ENNReal.rpow (rho γ (M ω) α₁ α₂ α₃)
        (-sExp γ α₁ α₂ α₃) ∂P) ∧
      (∫⁻ ω,
        ENNReal.rpow (rho γ (M ω) α₁ α₂ α₃)
          (-sExp γ α₁ α₂ α₃) ∂P) < ⊤ := by
  obtain ⟨hz, ha, hai, _he, hb, hi, hii⟩ :=
    extendedSeiberg3_coulomb_parameters γ α₁ α₂ α₃ hα
  exact rho_moment_eq_coulomb_moment P X hX γ hγ hγ2 M hM α₁ α₂ α₃ ▸ equatorGFF_extendedSeiberg_moment P X hX γ hγ hγ2 M hM
    _ hz _ α₃ ha hai hb hi hii

end DOZZ.Proofs
