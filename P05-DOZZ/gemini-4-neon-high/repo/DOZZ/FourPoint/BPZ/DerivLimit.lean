/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Statements.Hypergeom.WirtingerZ
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open MeasureTheory Filter Topology

namespace DOZZ.Proofs

/-- A pointwise limit of differentiable functions whose derivatives converge pointwise, with
local uniform bounds, to a continuous limit, is differentiable with the limit derivative. -/
theorem bpz_hasFDerivAt_of_tendsto_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : ℕ → ℂ → F} {f' : ℕ → ℂ → (ℂ →L[ℝ] F)} {g : ℂ → F}
    {g' : ℂ → (ℂ →L[ℝ] F)} {U : Set ℂ} (hU : IsOpen U)
    (hf : ∀ n, ∀ z ∈ U, HasFDerivAt (f n) (f' n z) z)
    (hlim : ∀ z ∈ U, Tendsto (fun n => f n z) atTop (𝓝 (g z)))
    (hlim' : ∀ z ∈ U, Tendsto (fun n => f' n z) atTop (𝓝 (g' z)))
    (hbd : ∀ z ∈ U, ∃ r > 0, ∃ C : ℝ, ∀ n, ∀ w ∈ Metric.ball z r, ‖f' n w‖ ≤ C)
    (hcont : ContinuousOn g' U) :
    ∀ z ∈ U, HasFDerivAt g (g' z) z := by
  have hsegMem {z h : ℂ} {r t : ℝ} (hh : ‖h‖ < r) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
      z + t • h ∈ Metric.ball z r := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg h)).trans_lt (by rwa [one_mul])
  intro z hz
  obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.isOpen_iff.mp hU z hz
  obtain ⟨r₁, hr₁, C, hC⟩ := hbd z hz
  let r : ℝ := min r₀ r₁
  have hrU : Metric.ball z r ⊆ U := (Metric.ball_subset_ball (min_le_left _ _)).trans hr₀U
  have hrC : ∀ n, ∀ w ∈ Metric.ball z r, ‖f' n w‖ ≤ C := fun n w hw =>
    hC n w (Metric.ball_subset_ball (min_le_right _ _) hw)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ρ hρ
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (hU.mem_nhds hz)) ρ hρ
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min hδ (lt_min hr₀ hr₁))] with h hh
  rw [mem_ball_zero_iff, lt_min_iff] at hh
  obtain ⟨hhδ, hhr⟩ := hh
  have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, z + t • h ∈ U := fun t ht => hrU (hsegMem hhr ht)
  have hder (n : ℕ) {t : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => f n (z + s • h)) (f' n (z + t • h) h) t :=
    (hf n _ (hseg t ht)).comp_hasDerivAt t (by simpa using ((hasDerivAt_id t).smul_const h).const_add z)
  have hae (n : ℕ) : AEStronglyMeasurable (fun t : ℝ => f' n (z + t • h) h) (volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
    (stronglyMeasurable_deriv (fun s : ℝ => f n (z + s • h))).aestronglyMeasurable.congr <|
      (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun t ht => (hder n (Set.uIoc_subset_uIcc ht)).deriv)
  have hbd_seg (n : ℕ) {t : ℝ} (ht : t ∈ Set.uIoc (0 : ℝ) 1) : ‖f' n (z + t • h) h‖ ≤ C * ‖h‖ :=
    ((f' n _).le_opNorm h).trans (mul_le_mul_of_nonneg_right (hrC n _ (hsegMem hhr (Set.uIoc_subset_uIcc ht))) (norm_nonneg h))
  have hform : g (z + h) - g z = ∫ t in (0 : ℝ)..1, g' (z + t • h) h :=
    tendsto_nhds_unique
      (((hlim _ (by simpa using hseg 1 (by simp))).sub (hlim _ hz)).congr fun n => by
        have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hder n ht)
          (intervalIntegrable_iff.2 ((integrableOn_const (by simp)).mono' (hae n)
            ((ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun t ht => hbd_seg n ht))))
        simpa using h1.symm)
      (intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C * ‖h‖)
        (Eventually.of_forall hae) (Eventually.of_forall fun n => Eventually.of_forall fun t ht => hbd_seg n ht)
        intervalIntegrable_const (Eventually.of_forall fun t ht =>
          ((ContinuousLinearMap.apply ℝ F h).continuous.tendsto _).comp (hlim' _ (hseg t (Set.uIoc_subset_uIcc ht)))))
  have hcts : ContinuousOn (fun t : ℝ => g' (z + t • h) h) (Set.uIcc (0 : ℝ) 1) :=
    (ContinuousLinearMap.apply ℝ F h).continuous.comp_continuousOn
      (hcont.comp (by fun_prop : Continuous fun t : ℝ => z + t • h).continuousOn hseg)
  rw [show g (z + h) - g z - g' z h = ∫ t in (0 : ℝ)..1, (g' (z + t • h) h - g' z h) by
    rw [intervalIntegral.integral_sub hcts.intervalIntegrable intervalIntegrable_const, intervalIntegral.integral_const, ← hform]; simp]
  have hbd_seg : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖g' (z + t • h) h - g' z h‖ ≤ ρ * ‖h‖ := fun t ht => by
    have hg := hδg (Metric.mem_ball.mp (hsegMem hhδ (Set.uIoc_subset_uIcc ht)))
    rw [dist_eq_norm] at hg
    exact ((g' (z + t • h) - g' z).le_opNorm h).trans (mul_le_mul_of_nonneg_right hg.le (norm_nonneg h))
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd_seg

/-- The Wirtinger derivative of a real differentiable function. -/
theorem bpz_wirtingerZ_ofReal {T : ℂ → ℝ} {DT : ℂ →L[ℝ] ℝ} {z : ℂ} (h : HasFDerivAt T DT z) :
    wirtingerZ (fun w => (T w : ℂ)) z = ((DT 1 : ℂ) - Complex.I * (DT Complex.I : ℂ)) / 2 := by
  have h' : HasFDerivAt (fun w => (T w : ℂ)) (Complex.ofRealCLM.comp DT) z := Complex.ofRealCLM.hasFDerivAt.comp z h
  rw [wirtingerZ, h'.fderiv]; simp

/-- The second Wirtinger derivative of a real twice differentiable function. -/
theorem bpz_wirtingerZ_wirtingerZ_ofReal {T : ℂ → ℝ} {DT : ℂ → ℂ →L[ℝ] ℝ}
    {D2T : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U)
    (h1 : ∀ w ∈ U, HasFDerivAt T (DT w) w) (h2 : HasFDerivAt DT D2T z) :
    wirtingerZ (wirtingerZ (fun w => (T w : ℂ))) z =
      ((D2T 1 1 : ℂ) - Complex.I * (D2T 1 Complex.I : ℂ) - Complex.I * (D2T Complex.I 1 : ℂ) -
        (D2T Complex.I Complex.I : ℂ)) / 4 := by
  have hev : wirtingerZ (fun w => (T w : ℂ)) =ᶠ[𝓝 z] fun w => ((DT w 1 : ℂ) - Complex.I * (DT w Complex.I : ℂ)) / 2 := by
    filter_upwards [hU.mem_nhds hz] with w hw using bpz_wirtingerZ_ofReal (h1 w hw)
  have hA (v : ℂ) := Complex.ofRealCLM.hasFDerivAt.comp z ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z h2)
  have hG' : HasFDerivAt (fun w => ((DT w 1 : ℂ) - Complex.I * (DT w Complex.I : ℂ)) / 2)
      ((2⁻¹ : ℂ) • (Complex.ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).comp D2T) -
        Complex.I • Complex.ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ Complex.I).comp D2T))) z := by
    convert ((hA 1).sub ((hA Complex.I).const_mul Complex.I)).const_mul (2⁻¹ : ℂ) using 2 with w
    simp [div_eq_inv_mul]
  rw [wirtingerZ, hev.fderiv_eq, hG'.fderiv]; simp
  linear_combination (((D2T Complex.I Complex.I : ℝ) : ℂ) / 4) * Complex.I_sq

/-- A C² criterion on an open set. -/
theorem bpz_contDiffOn_two_of {T : ℂ → ℝ} {DT : ℂ → ℂ →L[ℝ] ℝ}
    {D2T : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {U : Set ℂ} (hU : IsOpen U)
    (h1 : ∀ w ∈ U, HasFDerivAt T (DT w) w) (h2 : ∀ w ∈ U, HasFDerivAt DT (D2T w) w)
    (h3 : ContinuousOn D2T U) : ContDiffOn ℝ 2 T U := by
  have hd2 (w : ℂ) (hw : w ∈ U) : HasFDerivAt (fderiv ℝ T) (D2T w) w :=
    (h2 w hw).congr_of_eventuallyEq (by filter_upwards [hU.mem_nhds hw] with y hy using (h1 y hy).fderiv)
  have hC1 : ContDiffOn ℝ 1 (fderiv ℝ T) U := by
    simpa using (contDiffOn_succ_iff_fderiv_of_isOpen (n := (0 : WithTop ℕ∞)) hU).2
      ⟨fun w hw => (hd2 w hw).differentiableAt.differentiableWithinAt, by simp,
        contDiffOn_zero.2 (h3.congr fun w hw => (hd2 w hw).fderiv)⟩
  simpa [one_add_one_eq_two] using (contDiffOn_succ_iff_fderiv_of_isOpen (n := (1 : WithTop ℕ∞)) hU).2
    ⟨fun w hw => (h1 w hw).differentiableAt.differentiableWithinAt, by simp, hC1⟩

end DOZZ.Proofs
