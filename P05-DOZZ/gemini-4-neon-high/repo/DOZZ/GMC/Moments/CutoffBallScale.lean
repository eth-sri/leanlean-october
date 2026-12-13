/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Moments.RegularizedScale
public import DOZZ.GMC.Moments.OpenBallApproximation
public import DOZZ.GMC.Moments.CutoffSubunit
public import DOZZ.GMC.Construction.RegularizedGMCExpectedMeasure
public import DOZZ.GMC.Moments.ChaosLawFDDLimit
public import DOZZ.GMC.Moments.ScaleLimit
public import DOZZ.GMC.Moments.ExactScaleBallMoment
public import DOZZ.GMC.Annulus.CutoffScale

/-! Exact affine scaling for open-ball masses of the finite circle-cutoff chaos. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Distributions ENNReal NNReal BoundedContinuousFunction

namespace DOZZ.Proofs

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
  classical
  let _ : IsProbabilityMeasure P := hX.1
  let c : ℝ := 2 * s
  let r : ℝ := Real.log (1 / δ) + Real.log c
  have hc : 0 < c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := by dsimp [c]; linarith
  have hrad : c * (1 / 2 : ℝ) = s := by dsimp [c]; ring
  have htargetParam : r - Real.log c = Real.log (1 / δ) := by dsimp [r]; ring
  have hδrec : Real.exp (-Real.log (1 / δ)) = δ := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  have hδc : Real.exp (-r) = δ / c := by
    rw [show -r = -Real.log (1 / δ) + -Real.log c by dsimp [r]; ring,
      Real.exp_add, hδrec, Real.exp_neg, Real.exp_log hc, div_eq_mul_inv]
  have hsourceCut : ∀ x : {w : ℂ // w ∈ Metric.closedBall (0 : ℂ) (1 / 2 : ℝ)},
      ‖x.1‖ + Real.exp (-r) ≤ 1 := fun x => by
    have hx : ‖x.1‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall] using x.2
    have hδcHalf : δ / c ≤ 1 / 2 := (div_le_iff₀ hc).2 (by dsimp [c]; linarith)
    rw [hδc]; linarith
  have htargetCut : ∀ x : {w : ℂ // w ∈ Metric.closedBall (0 : ℂ) (1 / 2 : ℝ)},
      ‖z + c • x.1‖ + Real.exp (-(r - Real.log c)) ≤ 1 := fun x => by
    have hx : ‖x.1‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall] using x.2
    have hnorm : ‖z + c • x.1‖ ≤ ‖z‖ + s :=
      (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg hc.le]; nlinarith [hrad])
    rw [htargetParam, hδrec]; linarith
  let G : Measure ℝ := gaussianReal 0 ⟨-Real.log c, neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩
  let targetMass : Ω → ℝ≥0∞ := fun ω => regularizedGMC P Xc γ (r - Real.log c) ω (Metric.ball z (c * (1 / 2)))
  let sourceMass : Ω → ℝ≥0∞ := fun ω => regularizedGMC P Xc γ r ω (Metric.ball 0 (1 / 2))
  let scaleFactor : ℝ → ℝ := fun w => c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 * (-Real.log c))
  have hscaleM : Measurable scaleFactor := by dsimp [scaleFactor]; fun_prop
  have htargetMassM : AEMeasurable targetMass P :=
    regularizedGMC_mass_aemeasurable P X hX Xc hXc γ _ _ Metric.isOpen_ball.measurableSet
  have hsourceMassM : AEMeasurable sourceMass P :=
    regularizedGMC_mass_aemeasurable P X hX Xc hXc γ _ _ Metric.isOpen_ball.measurableSet
  have hlaw := regularizedGMC_affine_openBall_mass_law_CutoffScale P X hX γ Xc hXc
    (a := z) (c := c) (R := 1 / 2) (r := r) hc hc1 (by norm_num) (by norm_num)
    (by rw [hrad]; linarith) hsourceCut htargetCut
  let ψ : (Fin 1 → ℝ) → ℝ≥0∞ := fun v => ENNReal.rpow (ENNReal.ofReal (v 0)) p
  have hψ : Measurable ψ := by dsimp [ψ]; fun_prop
  have htargetVecM : AEMeasurable (fun ω (_ : Fin 1) => (targetMass ω).toReal) P :=
    aemeasurable_pi_iff.2 fun _ => ENNReal.measurable_toReal.comp_aemeasurable htargetMassM
  have hsourceVecM : AEMeasurable (fun q : Ω × ℝ => fun _ : Fin 1 => scaleFactor q.2 * (sourceMass q.1).toReal) (P.prod G) :=
    aemeasurable_pi_iff.2 fun _ => (hscaleM.comp_aemeasurable measurable_snd.aemeasurable).mul
      ((ENNReal.measurable_toReal.comp_aemeasurable hsourceMassM).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst)
  have hscaleEq : ∫⁻ ω, ENNReal.rpow (targetMass ω) p ∂P =
      ENNReal.ofReal (c ^ (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2)) *
        ∫⁻ ω, ENNReal.rpow (sourceMass ω) p ∂P := by
    calc ∫⁻ ω, ENNReal.rpow (targetMass ω) p ∂P
        = ∫⁻ ω, ψ (fun _ => (targetMass ω).toReal) ∂P := lintegral_congr_ae <|
            (regularizedGMC_finite_ae P X hX Xc hXc γ (r - Real.log c)).mono fun ω hω => by
              let _ := hω; simp [ψ, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ = ∫⁻ v, ψ v ∂Measure.map (fun ω (_ : Fin 1) => (targetMass ω).toReal) P :=
            (lintegral_map' hψ.aemeasurable htargetVecM).symm
      _ = ∫⁻ v, ψ v ∂Measure.map (fun q : Ω × ℝ => fun _ : Fin 1 => scaleFactor q.2 * (sourceMass q.1).toReal) (P.prod G) := by
            rw [hlaw]
      _ = ∫⁻ q, ψ (fun _ => scaleFactor q.2 * (sourceMass q.1).toReal) ∂P.prod G :=
            lintegral_map' hψ.aemeasurable hsourceVecM
      _ = ∫⁻ q, ENNReal.rpow (sourceMass q.1) p * ENNReal.rpow (ENNReal.ofReal (scaleFactor q.2)) p ∂P.prod G :=
            lintegral_congr_ae <| (Measure.quasiMeasurePreserving_fst.ae
              (regularizedGMC_finite_ae P X hX Xc hXc γ r)).mono fun q hq => by
              let _ := hq; have hnt : sourceMass q.1 ≠ ∞ := measure_ne_top _ _
              dsimp [ψ]
              rw [ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hnt,
                ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hnt, mul_comm]
      _ = (∫⁻ ω, ENNReal.rpow (sourceMass ω) p ∂P) *
            ∫⁻ w, ENNReal.rpow (ENNReal.ofReal (scaleFactor w)) p ∂G :=
            lintegral_prod_mul (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hsourceMassM)
              ((ENNReal.continuous_rpow_const.measurable.comp (ENNReal.measurable_ofReal.comp hscaleM)).aemeasurable)
      _ = _ := by rw [gaussianScaleFactor_rpow_integral γ c p hc hc1, mul_comm]
  rw [htargetParam, hrad] at hscaleEq
  exact hscaleEq.le.trans <| mul_le_mul_left'
    (regularizedGMC_subunit_moment_le P X hX Xc hXc γ r (Metric.ball 0 (1 / 2))
      Metric.isOpen_ball.measurableSet p hp hp1) _

end DOZZ.Proofs
