/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Construction.AdmissibleCircleTestFatou
public import DOZZ.GMC.Construction.ReferenceMeasureFinite
public import DOZZ.GMC.Construction.FiniteMeasureTotalize
public import DOZZ.GMC.Construction.ReferenceMeasureTight
public import DOZZ.GMC.Construction.RegularizedGMCExpectedMeasure
public import DOZZ.GMC.Construction.CircleCutoffTestMass
public import DOZZ.GMC.CircleAverageCutoffIntensity
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! An admissible whole-plane circle-chaos version has finite expected total mass. -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Distributions CompactlySupported

noncomputable section

namespace DOZZ.Proofs

private def massCutoff (n : ℕ) : BoundedContinuousFunction ℂ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => max 0 (min 1 ((n : ℝ) + 1 - ‖x‖)), by fun_prop⟩ 1
    fun x y => by
      have hx : 0 ≤ max 0 (min 1 ((n : ℝ) + 1 - ‖x‖)) ∧ max 0 (min 1 ((n : ℝ) + 1 - ‖x‖)) ≤ 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have hy : 0 ≤ max 0 (min 1 ((n : ℝ) + 1 - ‖y‖)) ∧ max 0 (min 1 ((n : ℝ) + 1 - ‖y‖)) ≤ 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      rw [Real.dist_eq]; change |max 0 (min 1 ((n : ℝ) + 1 - ‖x‖)) - max 0 (min 1 ((n : ℝ) + 1 - ‖y‖))| ≤ 1
      rw [abs_le]; constructor <;> linarith

private lemma massCutoff_bounds (n : ℕ) (x : ℂ) : 0 ≤ massCutoff n x ∧ massCutoff n x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma massCutoff_eq_one {n : ℕ} {x : ℂ} (hx : x ∈ Metric.closedBall (0 : ℂ) (n : ℝ)) :
    massCutoff n x = 1 := by
  have : ‖x‖ ≤ (n : ℝ) := by simpa [Metric.mem_closedBall] using hx
  change max 0 (min 1 ((n : ℝ) + 1 - ‖x‖)) = 1
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma massCutoff_eq_zero {n : ℕ} {x : ℂ} (hx : x ∉ Metric.closedBall (0 : ℂ) ((n : ℝ) + 1)) :
    massCutoff n x = 0 := by
  have : (n : ℝ) + 1 < ‖x‖ := lt_of_not_ge (by simpa [Metric.mem_closedBall] using hx)
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

private lemma mul_massCutoff_hasCompactSupport (f : BoundedContinuousFunction ℂ ℝ) (n : ℕ) :
    HasCompactSupport (f * massCutoff n : ℂ → ℝ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ((n : ℝ) + 1)) fun x hx =>
    by_contra fun hout => hx (by simp [massCutoff_eq_zero hout])

private lemma admissible_expected_lintegral_le
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ : ℝ)
    (M : Ω → Measure ℂ)
    (hM : IsAdmissibleGMCVersion P Set.univ (fun x => normPlus x ^ (-4 : ℝ))
      (fun ω ε x => Xc ω x (Real.log (1 / ε))) γ M)
    (g : BoundedContinuousFunction ℂ ℝ) (hg0 : ∀ x, 0 ≤ g x) :
    ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (g x) ∂M ω ∂P ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂gmcReferenceMeasure := by
  have hmono : ∀ x, Monotone fun n => massCutoff n x := fun x n m hnm =>
    max_le_max le_rfl (min_le_min le_rfl (by linarith [show (n : ℝ) ≤ m by exact_mod_cast hnm]))
  have hlim : ∀ x, Tendsto (fun n => massCutoff n x) atTop (𝓝 1) := fun x => by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    exact tendsto_const_nhds.congr' <| Filter.eventually_atTop.2 ⟨N, fun n hn =>
      (massCutoff_eq_one (by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact le_trans (le_of_lt hN) (by exact_mod_cast hn))).symm⟩
  let A := fun n ω => ∫⁻ x, ENNReal.ofReal ((g * massCutoff n) x) ∂M ω
  have hABound := fun n => by
    have hnn : ∀ x, 0 ≤ (g * massCutoff n) x := fun x => mul_nonneg (hg0 x) (massCutoff_bounds n x).1
    have hcs := mul_massCutoff_hasCompactSupport g n
    have hconv : ∀ ω, A n ω = ENNReal.ofReal (∫ x, (g * massCutoff n) x ∂M ω) := fun ω => by
      have : IsFiniteMeasureOnCompacts (M ω) := ⟨fun K hK => hM.2.2.1 ω K hK (subset_univ K)⟩
      exact (ofReal_integral_eq_lintegral_ofReal
        ((g * massCutoff n).continuous.integrable_of_hasCompactSupport hcs) (ae_of_all _ hnn)).symm
    calc ∫⁻ ω, A n ω ∂P = ∫⁻ ω, ENNReal.ofReal (∫ x, (g * massCutoff n) x ∂M ω) ∂P :=
          lintegral_congr hconv
      _ ≤ ∫⁻ x, ENNReal.ofReal ((g * massCutoff n) x) ∂gmcReferenceMeasure :=
          admissibleCircleVersion_expected_test_le P X hX Xc hXc γ M hM (g * massCutoff n) hnn hcs
      _ ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂gmcReferenceMeasure :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (hg0 x) (massCutoff_bounds n x).2)
  refine le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone
    (fun n => ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp
      (g * massCutoff n).continuous.measurable)).comp hM.1).aemeasurable)
    (ae_of_all _ fun ω n m hnm => lintegral_mono fun x => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hmono x hnm) (hg0 x)))
    (ae_of_all _ fun ω => lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (ENNReal.measurable_ofReal.comp (g * massCutoff n).continuous.measurable).aemeasurable)
      (ae_of_all _ fun x n m hnm => ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hmono x hnm) (hg0 x)))
      (ae_of_all _ fun x => ENNReal.tendsto_ofReal (by simpa using tendsto_const_nhds.mul (hlim x))))) hABound

private lemma cutoff_error_le (μ : Measure ℂ) [IsFiniteMeasure μ]
    (f : BoundedContinuousFunction ℂ ℝ) (R : ℕ) :
    ‖∫ x, f x ∂μ - ∫ x, (f * massCutoff R) x ∂μ‖ ≤
      ‖f‖ * (μ (Metric.closedBall (0 : ℂ) (R : ℝ))ᶜ).toReal := by
  let tail : Set ℂ := (Metric.closedBall (0 : ℂ) (R : ℝ))ᶜ
  have htail : MeasurableSet tail := Metric.isClosed_closedBall.measurableSet.compl
  have hfint : Integrable (fun x => f x) μ := f.integrable μ
  have hgint : Integrable (fun x => (f * massCutoff R) x) μ := (f * massCutoff R).integrable μ
  rw [← integral_sub hfint hgint]
  calc ‖∫ x, (f x - (f * massCutoff R) x) ∂μ‖
      ≤ ∫ x, ‖f x - (f * massCutoff R) x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, tail.indicator (fun _ => ‖f‖) x ∂μ := integral_mono (hfint.sub hgint).norm
        ((integrable_const ‖f‖).indicator htail) fun x => by
          by_cases hx : x ∈ tail
          · rw [indicator_of_mem hx, show f x - (f * massCutoff R) x = f x * (1 - massCutoff R x) by
              change f x - f x * massCutoff R x = _; ring, Real.norm_eq_abs, abs_mul]
            have hb := massCutoff_bounds R x
            calc |f x| * |1 - massCutoff R x| ≤ |f x| * 1 :=
                  mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
              _ ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
          · rw [indicator_of_notMem hx]
            simp [massCutoff_eq_one (by simpa [tail] using hx : x ∈ Metric.closedBall (0 : ℂ) (R : ℝ))]
    _ = ‖f‖ * (μ tail).toReal := by
        rw [integral_indicator_const _ htail, Measure.real_def, smul_eq_mul, mul_comm]

private lemma cutoff_prob_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : Ω → Measure ℂ) (hνmeas : Measurable ν) (hνfin : ∀ᵐ ω ∂P, IsFiniteMeasure (ν ω))
    (f : BoundedContinuousFunction ℂ ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    {C : ℝ≥0∞} (hC : ∫⁻ ω, ν ω (Metric.closedBall (0 : ℂ) ((n + 1 : ℕ) : ℝ))ᶜ ∂P ≤ C) :
    P {ω | ε / 3 ≤ ‖∫ x, f x ∂ν ω - ∫ x, (f * massCutoff (n + 1)) x ∂ν ω‖} ≤
      C / ENNReal.ofReal (ε / (3 * (‖f‖ + 1))) := by
  let tail : Set ℂ := (Metric.closedBall (0 : ℂ) ((n + 1 : ℕ) : ℝ))ᶜ
  let q : ℝ≥0∞ := ENNReal.ofReal (ε / (3 * (‖f‖ + 1)))
  have hB : 0 < ‖f‖ + 1 := by linarith [norm_nonneg f]
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.2 (div_pos hε (by positivity))).ne'
  calc P {ω | ε / 3 ≤ ‖∫ x, f x ∂ν ω - ∫ x, (f * massCutoff (n + 1)) x ∂ν ω‖}
      ≤ P {ω | q ≤ ν ω tail} := measure_mono_ae <| hνfin.mono fun ω hfin hω => by
        have herr := @cutoff_error_le (ν ω) hfin f (n + 1)
        have hlarge : ε / 3 ≤ ‖f‖ * (ν ω tail).toReal := hω.trans (by simpa [tail] using herr)
        exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 <| (div_le_iff₀ (by positivity)).2 <| by
          linarith [ENNReal.toReal_nonneg (a := ν ω tail)]
    _ ≤ (∫⁻ ω, ν ω tail ∂P) / q := meas_ge_le_lintegral_div
        ((Measure.measurable_coe Metric.isClosed_closedBall.measurableSet.compl).comp hνmeas).aemeasurable
        hq0 ENNReal.ofReal_ne_top
    _ ≤ C / q := ENNReal.div_le_div_right hC q

/-- An admissible whole-plane circle version, after modification on one null set, satisfies the
global bounded-continuous-test convergence predicate `IsGMCOf`. -/
theorem admissibleCircleVersion_to_IsGMCOf
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (M : Ω → Measure ℂ)
    (hM : IsAdmissibleGMCVersion P Set.univ (fun x => normPlus x ^ (-4 : ℝ))
      (fun ω ε x => Xc ω x (Real.log (1 / ε))) γ M) :
    ∃ N : Ω → Measure ℂ,
      (∀ ω, IsFiniteMeasure (N ω)) ∧ IsGMCOf P X γ N ∧ ∀ᵐ ω ∂P, N ω = M ω := by
  classical
  have hMtot : ∫⁻ ω, M ω Set.univ ∂P ≤ gmcReferenceMeasure Set.univ := by
    simpa using admissible_expected_lintegral_le P X hX Xc hXc γ M hM
      (BoundedContinuousFunction.const ℂ (1 : ℝ)) (fun _ => zero_le_one)
  have hMfinite : ∀ᵐ ω ∂P, IsFiniteMeasure (M ω) :=
    (ae_lt_top ((Measure.measurable_coe MeasurableSet.univ).comp hM.1)
      (lt_of_le_of_lt hMtot (lt_top_iff_ne_top.mpr gmcReferenceMeasure_univ_ne_top)).ne).mono fun _ h => ⟨h⟩
  obtain ⟨N, hNmeas, hNfinite, hNM⟩ := exists_everywhere_finite_measure_version P M hM.1 hMfinite
  have hNtail : ∀ n : ℕ, ∫⁻ ω, N ω (Metric.closedBall (0 : ℂ) ((n + 1 : ℕ) : ℝ))ᶜ ∂P ≤
      gmcReferenceMeasure (Metric.closedBall (0 : ℂ) (n : ℝ))ᶜ := fun n => by
    let g : BoundedContinuousFunction ℂ ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨fun x => max 0 (min 1 (‖x‖ - (n : ℝ))), by fun_prop⟩ 1
        fun x y => by
          have hx : 0 ≤ max 0 (min 1 (‖x‖ - (n : ℝ))) ∧ max 0 (min 1 (‖x‖ - (n : ℝ))) ≤ 1 :=
            ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
          have hy : 0 ≤ max 0 (min 1 (‖y‖ - (n : ℝ))) ∧ max 0 (min 1 (‖y‖ - (n : ℝ))) ≤ 1 :=
            ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
          rw [Real.dist_eq]; change |max 0 (min 1 (‖x‖ - (n : ℝ))) - max 0 (min 1 (‖y‖ - (n : ℝ)))| ≤ 1
          rw [abs_le]; constructor <;> linarith
    let tailL : Set ℂ := (Metric.closedBall (0 : ℂ) ((n + 1 : ℕ) : ℝ))ᶜ
    have hMtail : ∫⁻ ω, M ω tailL ∂P ≤ gmcReferenceMeasure (Metric.closedBall (0 : ℂ) (n : ℝ))ᶜ :=
      calc ∫⁻ ω, M ω tailL ∂P
          ≤ ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (g x) ∂M ω ∂P := lintegral_mono fun ω => by
            rw [← setLIntegral_one, ← lintegral_indicator Metric.isClosed_closedBall.measurableSet.compl]
            refine lintegral_mono fun x => ?_
            by_cases hx : x ∈ tailL
            · have hlt : (n : ℝ) + 1 < ‖x‖ := lt_of_not_ge (by simpa [tailL, Metric.mem_closedBall] using hx)
              have hg1 : g x = 1 := by
                change max 0 (min 1 (‖x‖ - (n : ℝ))) = 1
                rw [min_eq_left (by linarith), max_eq_right zero_le_one]
              rw [indicator_of_mem hx, hg1, ENNReal.ofReal_one]
            · rw [indicator_of_notMem hx]; exact zero_le
        _ ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂gmcReferenceMeasure :=
            admissible_expected_lintegral_le P X hX Xc hXc γ M hM g (fun _ => le_max_left _ _)
        _ ≤ gmcReferenceMeasure (Metric.closedBall (0 : ℂ) (n : ℝ))ᶜ := by
            rw [← setLIntegral_one, ← lintegral_indicator Metric.isClosed_closedBall.measurableSet.compl]
            refine lintegral_mono fun x => ?_
            by_cases hx : x ∈ (Metric.closedBall (0 : ℂ) (n : ℝ))ᶜ
            · rw [indicator_of_mem hx]
              exact ENNReal.ofReal_le_one.2 (max_le zero_le_one (min_le_left _ _))
            · have hle : ‖x‖ ≤ (n : ℝ) := by simpa [Metric.mem_closedBall] using hx
              have hg0 : g x = 0 := by
                change max 0 (min 1 (‖x‖ - (n : ℝ))) = 0
                exact max_eq_left ((min_le_right _ _).trans (by linarith))
              rw [indicator_of_notMem hx, hg0, ENNReal.ofReal_zero]
    exact (lintegral_congr_ae (hNM.mono fun ω hω => by rw [hω])).trans_le hMtail
  refine ⟨N, hNfinite, ⟨hNfinite, ⟨Xc, hXc, fun f => tendstoInMeasure_iff_norm.2 fun ε hε => ?_⟩⟩, hNM⟩
  let q : ℝ≥0∞ := ENNReal.ofReal (ε / (3 * (‖f‖ + 1)))
  let refTail : ℕ → ℝ≥0∞ := fun n => gmcReferenceMeasure (Metric.closedBall (0 : ℂ) (n : ℝ))ᶜ
  have hB : 0 < ‖f‖ + 1 := by linarith [norm_nonneg f]
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.2 (div_pos hε (by positivity))).ne'
  have hprobCore : ∀ n : ℕ, Tendsto (fun r : ℝ => P {ω | ε / 3 ≤
      ‖∫ x, (f * massCutoff (n + 1)) x ∂regularizedGMC P Xc γ r ω -
        ∫ x, (f * massCutoff (n + 1)) x ∂N ω‖}) atTop (𝓝 0) := fun n => by
    let fc := f * massCutoff (n + 1)
    have hMlim := hM.2.2.2 fc (mul_massCutoff_hasCompactSupport f (n + 1)) (subset_univ _)
    have hcoreM : TendstoInMeasure P (fun r ω => ∫ x, fc x ∂regularizedGMC P Xc γ r ω) atTop
        (fun ω => ∫ x, fc x ∂M ω) :=
      TendstoInMeasure.congr (fun r => ae_of_all _ fun ω =>
        circleCutoff_testMass_eq_regularizedGMC P X hX Xc hXc γ r ω fc) (ae_of_all _ fun _ => rfl) hMlim
    simpa [fc, norm_sub_rev] using tendstoInMeasure_iff_norm.1
      (tendstoInMeasure_integral_after_ae_measure_change _ M N fc hNM hcoreM) (ε / 3) (by positivity)
  have hEventBound : ∀ (n : ℕ) (r : ℝ), P {ω | ε ≤ ‖∫ x, f x ∂regularizedGMC P Xc γ r ω - ∫ x, f x ∂N ω‖} ≤
      refTail n / q + P {ω | ε / 3 ≤ ‖∫ x, (f * massCutoff (n + 1)) x ∂regularizedGMC P Xc γ r ω -
        ∫ x, (f * massCutoff (n + 1)) x ∂N ω‖} + refTail n / q := fun n r => by
    let fc := f * massCutoff (n + 1)
    let Ir := fun ω => ∫ x, f x ∂regularizedGMC P Xc γ r ω
    let Irc := fun ω => ∫ x, fc x ∂regularizedGMC P Xc γ r ω
    let IN := fun ω => ∫ x, f x ∂N ω
    let INc := fun ω => ∫ x, fc x ∂N ω
    have hsub : {ω | ε ≤ ‖Ir ω - IN ω‖} ⊆
        {ω | ε / 3 ≤ ‖Ir ω - Irc ω‖} ∪ ({ω | ε / 3 ≤ ‖Irc ω - INc ω‖} ∪ {ω | ε / 3 ≤ ‖IN ω - INc ω‖}) := by
      intro ω hω; by_contra h; simp only [mem_union, mem_ofPred_eq, not_or, not_le] at h
      linarith [show ε ≤ ‖Ir ω - IN ω‖ from hω, h.1, h.2.1, h.2.2,
        norm_sub_le_norm_sub_add_norm_sub (Ir ω) (Irc ω) (IN ω),
        norm_sub_le_norm_sub_add_norm_sub (Irc ω) (INc ω) (IN ω),
        norm_sub_rev (IN ω) (INc ω)]
    have hE1 : P {ω | ε / 3 ≤ ‖Ir ω - Irc ω‖} ≤ refTail n / q :=
      cutoff_prob_le P (regularizedGMC P Xc γ r) (regularizedGMC_measurable P X hX Xc hXc γ r)
        (regularizedGMC_finite_ae P X hX Xc hXc γ r) f n hε <| by
          rw [regularizedGMC_lintegral_eq_reference P X hX Xc hXc γ r _
            Metric.isClosed_closedBall.measurableSet.compl]
          exact measure_mono <| compl_subset_compl.2 <| Metric.closedBall_subset_closedBall (by push_cast; linarith)
    have hE3 : P {ω | ε / 3 ≤ ‖IN ω - INc ω‖} ≤ refTail n / q :=
      cutoff_prob_le P N hNmeas (ae_of_all _ hNfinite) f n hε (hNtail n)
    calc P {ω | ε ≤ ‖Ir ω - IN ω‖}
        ≤ P ({ω | ε / 3 ≤ ‖Ir ω - Irc ω‖} ∪ ({ω | ε / 3 ≤ ‖Irc ω - INc ω‖} ∪ {ω | ε / 3 ≤ ‖IN ω - INc ω‖})) :=
          measure_mono hsub
      _ ≤ P {ω | ε / 3 ≤ ‖Ir ω - Irc ω‖} + P {ω | ε / 3 ≤ ‖Irc ω - INc ω‖} + P {ω | ε / 3 ≤ ‖IN ω - INc ω‖} := by
          rw [add_assoc]; exact (measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _)
      _ ≤ _ := by grw [hE1, hE3]
  have hTailDiv : Tendsto (fun n => refTail n / q) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.div_const (b := q) gmcReferenceMeasure_compl_closedBall_tendsto_zero (Or.inr hq0)
  have hSumZero : Tendsto (fun n => refTail n / q + 0 + refTail n / q) atTop (𝓝 0) := by
    simpa using (hTailDiv.add (tendsto_const_nhds (x := (0 : ℝ≥0∞)))).add hTailDiv
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (hSumZero.eventually (Iio_mem_nhds hδ))
  have hSum : Tendsto (fun r => refTail n / q + P {ω | ε / 3 ≤ ‖∫ x, (f * massCutoff (n + 1)) x ∂regularizedGMC P Xc γ r ω -
      ∫ x, (f * massCutoff (n + 1)) x ∂N ω‖} + refTail n / q) atTop (𝓝 (refTail n / q + 0 + refTail n / q)) :=
    (tendsto_const_nhds.add (hprobCore n)).add tendsto_const_nhds
  filter_upwards [hSum.eventually (Iio_mem_nhds (hn n le_rfl))] with r hr
  exact (hEventBound n r).trans hr.le

end DOZZ.Proofs
