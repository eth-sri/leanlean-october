/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GFFStructure.CircleCovariance
public import DOZZ.GMC.FiniteGaussianTilt
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public noncomputable section

section

/-! Circle potentials for the GMC admissibility estimates. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology _root_.Set Real
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

def circleKernel (x : ℂ) (r : ℝ) (y : ℂ) (s : ℝ) : ℝ :=
  ∫ u, ∫ v, gffKernel u v ∂circleMeasure y s ∂circleMeasure x r

namespace CirclePotential

/-! ### Circle measures as circle averages -/

/-- Integrals against `circleMeasure x r` are circle averages over the circle of radius
`e^{-r}`. -/
theorem integral_circleMeasure_eq_circleAverage {f : ℂ → ℝ} (hf : Measurable f) (x : ℂ)
    (r : ℝ) : ∫ u, f u ∂circleMeasure x r = circleAverage f x (Real.exp (-r)) := by
  unfold circleMeasure
  rw [integral_smul_measure, integral_map (continuous_circleMap x _).measurable.aemeasurable
    hf.aestronglyMeasurable, ← intervalIntegral.integral_of_le (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  rfl

/-! ### Elementary real inequalities -/

/-- `log b + log⁺ (b⁻¹ * t) = log (max t b)` for `b > 0` and `t ≥ 0`. -/
theorem log_add_posLog_eq {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    Real.log b + Real.posLog (b⁻¹ * t) = Real.log (max t b) := by
  rw [Real.posLog_eq_log_max_one (by positivity), ← Real.log_mul hb.ne' (by positivity),
    mul_max_of_nonneg _ _ hb.le, mul_one, mul_inv_cancel_left₀ hb.ne', max_comm]

/-- `log` is `1/b`-Lipschitz on `[b, ∞)`. -/
theorem abs_log_sub_log_le {p q b : ℝ} (hb : 0 < b) (hp : b ≤ p) (hq : b ≤ q) :
    |Real.log p - Real.log q| ≤ |p - q| / b := by
  wlog hpq : q ≤ p generalizing p q
  · grind
  have hq0 := lt_of_lt_of_le hb hq
  have hp0 := lt_of_lt_of_le hb hp
  rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hq0 hpq)), abs_of_nonneg (sub_nonneg.2 hpq), ← Real.log_div hp0.ne' hq0.ne']
  refine le_trans (Real.log_le_sub_one_of_pos (div_pos hp0 hq0)) ?_
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_left (sub_nonneg.2 hpq) hb hq)
  field_simp

/-! ### The regular part `h(u) = log |u|_+` -/

theorem continuous_log_normPlus : Continuous (fun u => Real.log (normPlus u)) := by
  exact Continuous.log (continuous_const.max continuous_norm)
    (fun u => (lt_of_lt_of_le one_pos (le_max_left 1 _)).ne')

theorem log_normPlus_nonneg (u : ℂ) : 0 ≤ Real.log (normPlus u) :=
  Real.log_nonneg (le_max_left _ _)

/-- `h = log |·|_+` is `1`-Lipschitz. -/
theorem abs_log_normPlus_sub_le (u x : ℂ) :
    |Real.log (normPlus u) - Real.log (normPlus x)| ≤ ‖u - x‖ := by
  have := abs_log_sub_log_le one_pos (le_max_left 1 ‖u‖) (le_max_left 1 ‖x‖)
  refine le_trans this ?_
  rw [div_one, max_comm, max_comm 1]
  exact le_trans (abs_max_sub_max_le_abs _ _ _) (abs_norm_sub_norm_le u x)

/-! ### The truncated logarithm `u ↦ log (max ‖u - y‖ b)` -/

theorem continuous_log_max {y : ℂ} {b : ℝ} (hb : 0 < b) :
    Continuous (fun u => Real.log (max ‖u - y‖ b)) :=
  Continuous.log (((continuous_id.sub continuous_const).norm).max continuous_const)
    (fun _ => (lt_of_lt_of_le hb (le_max_right _ _)).ne')

theorem abs_log_max_sub_le (u x y : ℂ) {b : ℝ} (hb : 0 < b) :
    |Real.log (max ‖u - y‖ b) - Real.log (max ‖x - y‖ b)| ≤ ‖u - x‖ / b := by
  refine le_trans (abs_log_sub_log_le hb (le_max_right _ _) (le_max_right _ _)) ?_
  refine le_trans (div_le_div_of_nonneg_right (abs_max_sub_max_le_abs _ _ _) hb.le) ?_
  gcongr
  calc |‖u - y‖ - ‖x - y‖| ≤ ‖(u - y) - (x - y)‖ := abs_norm_sub_norm_le _ _
    _ = ‖u - x‖ := by ring

/-- Mathlib's circle average of `log ‖· - w‖`, in `max` form. -/
theorem circleAverage_log_norm_sub {c w : ℂ} {R : ℝ} (hR : 0 < R) :
    circleAverage (Real.log ‖· - w‖) c R = Real.log (max ‖w - c‖ R) := by
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hR.ne',
    log_add_posLog_eq hR (norm_nonneg _), norm_sub_rev]

/-- The circle average of `log ‖· - y‖` is at most that of `log (max ‖· - y‖ b)`
(the two integrands are ordered off the single point `y`). -/
theorem circleAverage_log_norm_sub_le (x y : ℂ) {a b : ℝ} (ha : a ≠ 0) (hb : 0 < b) :
    circleAverage (Real.log ‖· - y‖) x a ≤
      circleAverage (fun u => Real.log (max ‖u - y‖ b)) x a := by
  have hsub : circleAverage (fun u => Real.log (max ‖u - y‖ b) - Real.log ‖u - y‖) x a =
      circleAverage (fun u => Real.log (max ‖u - y‖ b)) x a -
        circleAverage (Real.log ‖· - y‖) x a :=
    circleAverage_fun_sub (continuous_log_max hb).continuousOn.circleIntegrable'
      (circleIntegrable_log_norm_sub_const a)
  have hcongr : circleAverage (fun u => Real.log (max ‖u - y‖ b) - Real.log ‖u - y‖) x a =
      circleAverage (fun u => max (Real.log (max ‖u - y‖ b) - Real.log ‖u - y‖) 0) x a := by
    apply circleAverage_congr_codiscreteWithin _ ha
    filter_upwards [compl_singleton_mem_codiscreteWithin y] with u hu
    exact (max_eq_left (sub_nonneg.2 (Real.log_le_log (norm_pos_iff.2 (sub_ne_zero.2 (Set.mem_compl_singleton_iff.1 hu))) (le_max_left _ _)))).symm
  have hnn : 0 ≤ circleAverage
      (fun u => max (Real.log (max ‖u - y‖ b) - Real.log ‖u - y‖) 0) x a :=
    circleAverage_nonneg_of_nonneg (fun u _ => le_max_right _ _)
  linarith

/-! ### The inner potential -/

/-- The circle average `C_y = ∫ h dσ_{y,s}` of the regular part. -/
def regAvg (y : ℂ) (s : ℝ) : ℝ :=
  circleAverage (fun v => Real.log (normPlus v)) y (Real.exp (-s))

/-- The inner potential `φ(u) = ∫ G(u, v) dσ_{y,s}(v)`. -/
def innerPot (y : ℂ) (s : ℝ) (u : ℂ) : ℝ :=
  -Real.log (max ‖u - y‖ (Real.exp (-s))) + Real.log (normPlus u) + regAvg y s

theorem continuous_innerPot (y : ℂ) (s : ℝ) : Continuous (innerPot y s) := by
  exact ((continuous_log_max (Real.exp_pos _)).neg.add continuous_log_normPlus).add
    continuous_const

theorem measurable_gffKernel (u : ℂ) : Measurable (gffKernel u) := by
  exact ((Real.measurable_log.comp (continuous_const.sub continuous_id).norm.measurable).neg.add
    measurable_const).add continuous_log_normPlus.measurable

theorem integral_gffKernel_circleMeasure (u y : ℂ) (s : ℝ) :
    ∫ v, gffKernel u v ∂circleMeasure y s = innerPot y s u := by
  rw [integral_circleMeasure_eq_circleAverage (measurable_gffKernel u)]
  rw [show gffKernel u = ((fun _ => Real.log (normPlus u)) + fun v => Real.log (normPlus v)) -
    (Real.log ‖· - u‖) by
    funext v
    simp only [gffKernel, Pi.add_apply, Pi.sub_apply, norm_sub_rev u v]
    ring,
    circleAverage_sub ((circleIntegrable_const _ _ _).add continuous_log_normPlus.continuousOn.circleIntegrable') (circleIntegrable_log_norm_sub_const _), circleAverage_add (circleIntegrable_const _ _ _)
    continuous_log_normPlus.continuousOn.circleIntegrable',
    circleAverage_const, circleAverage_log_norm_sub (Real.exp_pos (-s))]
  unfold innerPot regAvg
  ring

theorem circleKernel_eq (x y : ℂ) (r s : ℝ) :
    circleKernel x r y s = circleAverage (innerPot y s) x (Real.exp (-r)) := by
  simp [circleKernel, funext (integral_gffKernel_circleMeasure · y s),
    integral_circleMeasure_eq_circleAverage (continuous_innerPot y s).measurable]

theorem circleAverage_innerPot (x y : ℂ) (r s : ℝ) :
    circleAverage (innerPot y s) x (Real.exp (-r)) =
      -circleAverage (fun u => Real.log (max ‖u - y‖ (Real.exp (-s)))) x (Real.exp (-r)) +
        circleAverage (fun u => Real.log (normPlus u)) x (Real.exp (-r)) + regAvg y s := by
  rw [show innerPot y s = ((fun u => Real.log (normPlus u)) + fun _ => regAvg y s) -
    fun u => Real.log (max ‖u - y‖ (Real.exp (-s))) by
    funext u
    simp only [innerPot, Pi.add_apply, Pi.sub_apply]
    ring, circleAverage_sub (continuous_log_normPlus.continuousOn.circleIntegrable'.add (circleIntegrable_const _ _ _))
    (continuous_log_max (Real.exp_pos _)).continuousOn.circleIntegrable', circleAverage_add continuous_log_normPlus.continuousOn.circleIntegrable'
    (circleIntegrable_const _ _ _),
    circleAverage_const]
  ring

/-! ### Averages against a center value -/

theorem abs_circleAverage_sub_le {g : ℂ → ℝ} {c : ℂ} {R K : ℝ} (hg : CircleIntegrable g c R)
    (hK : ∀ u ∈ Metric.sphere c |R|, |g u - g c| ≤ K) : |circleAverage g c R - g c| ≤ K := by
  rw [abs_sub_le_iff]
  constructor
  · have := circleAverage_mono_on_of_le_circle (a := g c + K) hg
      (fun u hu => by grind)
    linarith
  · have := circleAverage_mono (circleIntegrable_const (g c - K) c R) hg
      (fun u hu => by grind)
    rw [circleAverage_const] at this
    linarith

theorem abs_circleAverage_log_normPlus_sub_le (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    |circleAverage (fun u => Real.log (normPlus u)) c ρ - Real.log (normPlus c)| ≤ ρ := by
  refine abs_circleAverage_sub_le continuous_log_normPlus.continuousOn.circleIntegrable'
    (fun u hu => ?_)
  rw [mem_sphere_iff_norm, abs_of_pos hρ] at hu
  exact hu.symm ▸ abs_log_normPlus_sub_le u c

theorem circleAverage_log_normPlus_bounds {c : ℂ} {R ρ : ℝ} (hR : 0 ≤ R) (hc : ‖c‖ ≤ R)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    0 ≤ circleAverage (fun u => Real.log (normPlus u)) c ρ ∧
      circleAverage (fun u => Real.log (normPlus u)) c ρ ≤ Real.log (1 + R) := by
  constructor
  · exact circleAverage_nonneg_of_nonneg (fun u _ => log_normPlus_nonneg u)
  · apply circleAverage_mono_on_of_le_circle continuous_log_normPlus.continuousOn.circleIntegrable'
    intro u hu
    rw [mem_sphere_iff_norm, abs_of_pos hρ0] at hu
    apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
    have := norm_sub_norm_le u c
    grind

end CirclePotential

open CirclePotential

theorem abs_circleKernel_sub_log_le : ∀ R : ℝ, 0 ≤ R → ∀ x y : ℂ, ‖x‖ ≤ R → ‖y‖ ≤ R → ∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
    |circleKernel x r y s -
        Real.log (1 / max ‖x - y‖ (max (Real.exp (-r)) (Real.exp (-s))))| ≤
      Real.log 3 + 2 * Real.log (1 + R) := by
  intro R hR x y hx hy r s hr hs
  have ha : 0 < Real.exp (-r) := Real.exp_pos _
  have hb : 0 < Real.exp (-s) := Real.exp_pos _
  have ha1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hb1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hMa : Real.exp (-r) ≤ max ‖x - y‖ (max (Real.exp (-r)) (Real.exp (-s))) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hMb : Real.exp (-s) ≤ max ‖x - y‖ (max (Real.exp (-r)) (Real.exp (-s))) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hMxy : ‖x - y‖ ≤ max ‖x - y‖ (max (Real.exp (-r)) (Real.exp (-s))) := le_max_left _ _
  have hMpos : 0 < max ‖x - y‖ (max (Real.exp (-r)) (Real.exp (-s))) := lt_of_lt_of_le ha hMa
  have hgI : CircleIntegrable (fun u => Real.log (max ‖u - y‖ (Real.exp (-s)))) x
      (Real.exp (-r)) := (continuous_log_max hb).continuousOn.circleIntegrable'
  -- upper bound on the average of the truncated logarithm
  have hg_upper : circleAverage (fun u => Real.log (max ‖u - y‖ (Real.exp (-s)))) x
      (Real.exp (-r)) ≤
        Real.log 3 + Real.log (max ‖x - y‖ (max (Real.exp (-r)) (Real.exp (-s)))) := by
    rw [← Real.log_mul (by norm_num) hMpos.ne']
    apply circleAverage_mono_on_of_le_circle hgI
    intro u hu
    rw [mem_sphere_iff_norm, abs_of_pos ha] at hu
    apply Real.log_le_log (lt_of_lt_of_le hb (le_max_right _ _))
    have := norm_sub_le_norm_sub_add_norm_sub u x y
    exact max_le (by linarith) (by linarith)
  -- lower bound on the average of the truncated logarithm
  have hg_lower : Real.log (max ‖x - y‖ (max (Real.exp (-r)) (Real.exp (-s)))) ≤
      circleAverage (fun u => Real.log (max ‖u - y‖ (Real.exp (-s)))) x (Real.exp (-r)) := by
    have hb_le : Real.log (Real.exp (-s)) ≤
        circleAverage (fun u => Real.log (max ‖u - y‖ (Real.exp (-s)))) x (Real.exp (-r)) := by
      have := circleAverage_mono (circleIntegrable_const _ x
        _) hgI (fun u _ => Real.log_le_log hb (le_max_right _ _))
      rwa [circleAverage_const] at this
    have hxy_le : Real.log (max ‖x - y‖ (Real.exp (-r))) ≤
        circleAverage (fun u => Real.log (max ‖u - y‖ (Real.exp (-s)))) x (Real.exp (-r)) := by
      have h1 := circleAverage_log_norm_sub_le x y ha.ne' hb
      rw [circleAverage_log_norm_sub ha, norm_sub_rev] at h1
      exact h1
    rw [← max_assoc]
    rcases le_total (max ‖x - y‖ (Real.exp (-r))) (Real.exp (-s)) with h | h
    · rw [max_eq_right h]
      exact hb_le
    · rw [max_eq_left h]
      exact hxy_le
  -- the regular parts
  have hhx := circleAverage_log_normPlus_bounds hR hx ha ha1
  have hhy := circleAverage_log_normPlus_bounds hR hy hb hb1
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlogR : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
  rw [circleKernel_eq, circleAverage_innerPot, one_div, Real.log_inv]
  unfold regAvg
  grind

theorem abs_circleKernel_sub_gffKernel_le : ∀ x y : ℂ, ∀ r s : ℝ, Real.exp (-r) + Real.exp (-s) ≤ ‖x - y‖ →
    |circleKernel x r y s - gffKernel x y| ≤ Real.exp (-r) + Real.exp (-s) := by
  intro x y r s hxy
  have ha : 0 < Real.exp (-r) := Real.exp_pos _
  have hb : 0 < Real.exp (-s) := Real.exp_pos _
  have hsphere : Set.EqOn (fun u => Real.log (max ‖u - y‖ (Real.exp (-s))))
      (Real.log ‖· - y‖) (Metric.sphere x |Real.exp (-r)|) := by
    intro u hu
    rw [mem_sphere_iff_norm, abs_of_pos ha] at hu
    have := norm_sub_le_norm_sub_add_norm_sub x u y
    rw [norm_sub_rev x u, hu] at this
    simp only [max_eq_left (show Real.exp (-s) ≤ ‖u - y‖ by linarith)]
  rw [circleKernel_eq, circleAverage_innerPot]
  conv_lhs => rhs; lhs; lhs; lhs; rhs; rw [circleAverage_congr_sphere hsphere, circleAverage_log_norm_sub ha, norm_sub_rev,
    max_eq_left (by linarith)]
  unfold gffKernel regAvg
  refine le_trans ?_ (add_le_add (abs_circleAverage_log_normPlus_sub_le x ha) (abs_circleAverage_log_normPlus_sub_le y hb))
  refine le_of_eq_of_le ?_ (abs_add_le _ _)
  ring_nf

theorem abs_circleKernel_sub_integral_gffKernel_le : ∀ x y : ℂ, ∀ r s : ℝ,
    |circleKernel x r y s - ∫ v, gffKernel x v ∂circleMeasure y s| ≤
      (Real.exp s + 1) * Real.exp (-r) := by
  intro x y r s
  rw [circleKernel_eq, CirclePotential.integral_gffKernel_circleMeasure]
  have ha : 0 < Real.exp (-r) := Real.exp_pos _
  have hb : 0 < Real.exp (-s) := Real.exp_pos _
  refine abs_circleAverage_sub_le (continuous_innerPot y s).continuousOn.circleIntegrable'
    (fun u hu => ?_)
  rw [mem_sphere_iff_norm, abs_of_pos ha] at hu
  conv_lhs => rhs; equals -(Real.log (max ‖u - y‖ (Real.exp (-s))) - Real.log (max ‖x - y‖ (Real.exp (-s)))) +
    (Real.log (normPlus u) - Real.log (normPlus x)) =>
    unfold innerPot
    ring
  calc |-(Real.log (max ‖u - y‖ (Real.exp (-s))) - Real.log (max ‖x - y‖ (Real.exp (-s)))) +
        (Real.log (normPlus u) - Real.log (normPlus x))|
      ≤ |-(Real.log (max ‖u - y‖ (Real.exp (-s))) - Real.log (max ‖x - y‖ (Real.exp (-s))))| +
        |Real.log (normPlus u) - Real.log (normPlus x)| := abs_add_le _ _
    _ = |Real.log (max ‖u - y‖ (Real.exp (-s))) - Real.log (max ‖x - y‖ (Real.exp (-s)))| +
        |Real.log (normPlus u) - Real.log (normPlus x)| := by rw [abs_neg]
    _ ≤ ‖u - x‖ / Real.exp (-s) + ‖u - x‖ := add_le_add (abs_log_max_sub_le u x y hb) (abs_log_normPlus_sub_le u x)
    _ = (Real.exp s + 1) * Real.exp (-r) := by conv_lhs => arg 1; equals Real.exp s * Real.exp (-r) =>
                                                 rw [hu, Real.exp_neg s, div_inv_eq_mul, mul_comm]
                                               rw [hu]; ring

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open MeasureTheory _root_.ProbabilityTheory
open scoped Distributions _root_.ENNReal _root_.NNReal

/-! Finite circle-average families are jointly Gaussian, by Gaussian closure of the field. -/

/-- Every finite family of circle averages of an equator GFF is centered jointly Gaussian. -/
theorem circleAverage_finite_family_jointly_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (p : ι → ℂ × ℝ) :
    IsCenteredJointlyGaussian P (fun ω i => Xc ω (p i).1 (p i).2) := by
  obtain ⟨hProcess, hMean⟩ := circleAverage_isGaussianProcess P X Xc hX hXc
  refine ⟨hX.1, ?_, ?_⟩
  · intro i
    exact hProcess.aemeasurable _
  · intro a
    let S : Ω → ℝ := fun ω => ∑ i, a i * Xc ω (p i).1 (p i).2
    have hLaw : HasGaussianLaw S P := by
      simpa only [S, smul_eq_mul] using
        (IsGaussianProcess.hasGaussianLaw_fun_sum (by
          have hParam : IsGaussianProcess
              (fun i => (Xc · (p i).1 (p i).2)) P := hProcess.comp_right p
          simpa only [smul_eq_mul] using hParam.smul a))
    have hMeanS : (∫ ω, S ω ∂P) = 0 := by
      rw [integral_finsetSum]
      · simp [integral_const_mul, hMean, mul_zero, Finset.sum_const_zero]
      · intro i hi
        exact (hProcess.hasGaussianLaw_eval (p i)).integrable.const_mul _
    refine ⟨hLaw.memLp_two, ?_⟩
    refine ⟨(Var[S; P]).toNNReal, ?_⟩
    simpa [hMeanS] using hLaw.map_eq_gaussianReal

end DOZZ.Proofs

section

/-! Circle-average Gaussianity, covariance, and admissibility for the GMC statements. -/

open MeasureTheory _root_.ProbabilityTheory
open scoped Distributions _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

/-- The second-moment covariance of two circle averages is their double-circle kernel energy. -/
theorem _root_.DOZZ.isCircleAverage_covariance
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ)
    (hXc : IsCircleAverage P X Xc) (x y : ℂ) (r s : ℝ) :
    gaussianCovariance P (fun ω => Xc ω x r) (fun ω => Xc ω y s) =
      ∫ u, ∫ v, gffKernel u v ∂circleMeasure y s ∂circleMeasure x r := by
  obtain ⟨_, hMean⟩ := circleAverage_isGaussianProcess P X Xc hX hXc
  calc
    gaussianCovariance P (fun ω => Xc ω x r) (fun ω => Xc ω y s) =
        ∫ ω, Xc ω x r * Xc ω y s ∂P := rfl
    _ = ProbabilityTheory.covariance (Xc · x r) (Xc · y s) P := by
      symm
      simp only [ProbabilityTheory.covariance]
      rw [hMean, hMean y s]
      simp
    _ = -circleLogPotential ‖x - y‖₊
          ⟨Real.exp (-r), Real.exp_pos _⟩ ⟨Real.exp (-s), Real.exp_pos _⟩ +
        circleLogPotential ‖x‖₊
          ⟨Real.exp (-r), Real.exp_pos _⟩ ⟨1, by norm_num⟩ +
        circleLogPotential ‖y‖₊
          ⟨Real.exp (-s), Real.exp_pos _⟩ ⟨1, by norm_num⟩ :=
      circleAverage_covariance P X Xc hX hXc x y r s
  symm
  rw [integral_integral_gffKernel_eq_logmax]
  simp_rw [norm_sub_rev y]
  rw [integral_logmax_circleMeasure_eq_closed,
    integral_log_normPlus_circleMeasure_eq_closed,
    integral_log_normPlus_circleMeasure_eq_closed y s]

end DOZZ.Proofs

namespace DOZZ.Proofs

theorem log_one_div_exp_neg_eq (t : ℝ) : Real.log (1 / Real.exp (-t)) = t := by
  simp

theorem exp_neg_log_one_div {ε : ℝ} (hε : 0 < ε) : Real.exp (-Real.log (1 / ε)) = ε := by
  rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε]

theorem log_one_div_nonneg_of_le_one {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : 0 ≤ Real.log (1 / ε) := by
  bound

theorem normPlus_pos (x : ℂ) : 0 < normPlus x :=
  lt_of_lt_of_le one_pos (le_max_left _ _)

theorem continuous_normPlus : Continuous normPlus :=
  continuous_const.max continuous_norm

/-- The circle-average family satisfies every clause of `IsAdmissibleLogRegularization`
on every open chart (bounded or not), given the explicit inputs below. -/
theorem circleAverage_admissible_of_inputs
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (U : Set ℂ) (hU : IsOpen U)
    -- (S1) joint Gaussianity of finitely many circle averages (Gaussian closure applied to
    -- mollified circles)
    (hJG : ∀ (n : ℕ) (p : Fin n → ℂ × ℝ),
      IsCenteredJointlyGaussian P (fun ω i => Xc ω (p i).1 (p i).2))
    -- (S2) the circle covariance (`isCircleAverage_covariance`)
    (hCov : ∀ x y r s, gaussianCovariance P (fun ω => Xc ω x r) (fun ω => Xc ω y s) =
      circleKernel x r y s)
    -- (D1) mixed logarithmic bound for radii at most one and centres in the `R`-ball
    (hD1 : ∀ R : ℝ, 0 ≤ R → ∀ x y : ℂ, ‖x‖ ≤ R → ‖y‖ ≤ R → ∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
      |circleKernel x r y s -
          Real.log (1 / max ‖x - y‖ (max (Real.exp (-r)) (Real.exp (-s))))| ≤
        Real.log 3 + 2 * Real.log (1 + R))
    -- (D2) separated circles: exact logarithm, 1-Lipschitz regular part
    (hD2 : ∀ x y : ℂ, ∀ r s : ℝ, Real.exp (-r) + Real.exp (-s) ≤ ‖x - y‖ →
      |circleKernel x r y s - gffKernel x y| ≤ Real.exp (-r) + Real.exp (-s))
    -- (D3) fine circle against a fixed circle: Lipschitz potential of the fixed circle
    (hD3 : ∀ x y : ℂ, ∀ r s : ℝ,
      |circleKernel x r y s - ∫ v, gffKernel x v ∂circleMeasure y s| ≤
        (Real.exp s + 1) * Real.exp (-r)) :
    IsAdmissibleLogRegularization P U (fun x => normPlus x ^ (-4 : ℝ)) 1
      (fun ω ε x => Xc ω x (Real.log (1 / ε))) := by
  -- compact sets lie in a centred closed ball of nonnegative radius
  have hball : ∀ K : Set ℂ, IsCompact K → ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ K, ‖x‖ ≤ R := by
    intro K hK
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hK.isBounded
    refine ⟨max R 0, le_max_right _ _, fun x hx => ?_⟩
    have := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  have hC0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ Real.log 3 + 2 * Real.log (1 + R) := by
    intro R hR
    have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h1 : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
    linarith
  refine
    { measurableAtScale := fun ε => hXc.1 (Real.log (1 / ε))
      openChart := hU
      densityContinuous := ?_
      densityPositive := fun x _ => Real.rpow_pos_of_pos (normPlus_pos x) _
      cutoffPositive := one_pos
      gaussian := fun n q _ => hJG n (fun i => ((q i).2, Real.log (1 / (q i).1)))
      covarianceBound := ?_
      coarseVarianceBound := ?_
      coarseMixedBound := ?_
      offDiagonalLimit := ?_
      fixedCoarseLimit := ?_ }
  · -- density
    exact (continuous_normPlus.rpow_const
      (fun x => Or.inl (normPlus_pos x).ne')).continuousOn
  · -- mixed logarithmic covariance bound
    intro K hK _
    obtain ⟨R, hR0, hR⟩ := hball K hK
    refine ⟨Real.log 3 + 2 * Real.log (1 + R), hC0 R hR0, ?_⟩
    intro ε δ hε hε1 hδ hδ1 x hx y hy
    have h := hD1 R hR0 x y (hR x hx) (hR y hy) _ _
      (log_one_div_nonneg_of_le_one hε hε1) (log_one_div_nonneg_of_le_one hδ hδ1)
    rw [exp_neg_log_one_div hε, exp_neg_log_one_div hδ] at h
    simpa [hCov] using h
  · -- coarse variance
    intro K hK _
    obtain ⟨R, hR0, hR⟩ := hball K hK
    refine ⟨Real.log 3 + 2 * Real.log (1 + R), hC0 R hR0, ?_⟩
    intro k _ x hx
    have h := hD1 R hR0 x x (hR x hx) (hR x hx) _ _
      (Nat.cast_nonneg k) (Nat.cast_nonneg k)
    rw [sub_self, norm_zero, max_self,
      max_eq_right (Real.exp_pos _).le, log_one_div_exp_neg_eq] at h
    simp only [log_one_div_exp_neg_eq]
    unfold gaussianVariance
    rw [hCov]
    exact h
  · -- same-centre mixed coarse covariance
    intro K hK _
    obtain ⟨R, hR0, hR⟩ := hball K hK
    refine ⟨Real.log 3 + 2 * Real.log (1 + R), hC0 R hR0, ?_⟩
    intro k _ ε hε hεk x hx
    have h := hD1 R hR0 x x (hR x hx) (hR x hx) _ _
      (Nat.cast_nonneg k) (log_one_div_nonneg_of_le_one hε (hεk.trans (Real.exp_le_one_iff.2 (by
        linarith))))
    rw [exp_neg_log_one_div hε, sub_self, norm_zero, max_eq_left hεk,
      max_eq_right (Real.exp_pos _).le, log_one_div_exp_neg_eq] at h
    simp only [log_one_div_exp_neg_eq, hCov]
    exact h
  · -- separated off-diagonal limit with continuous regular part
    refine ⟨fun x y => Real.log (normPlus x) + Real.log (normPlus y), ?_, ?_⟩
    · have hc :=
        continuous_normPlus.log (fun x => (normPlus_pos x).ne')
      exact ((hc.comp continuous_fst).add (hc.comp continuous_snd)).continuousOn
    · intro K _ _ s hs η hη
      refine ⟨min (s / 2) (η / 3), lt_min (by linarith) (by linarith), ?_⟩
      intro ε ε' hε hεδ hε' hε'δ x _ y _ hxy
      have hεs := hεδ.trans ((min_le_left _ _).trans (min_le_left _ _))
      have hε's := hε'δ.trans ((min_le_left _ _).trans (min_le_left _ _))
      have hεη := hεδ.trans ((min_le_left _ _).trans (min_le_right _ _))
      have hε'η := hε'δ.trans ((min_le_left _ _).trans (min_le_right _ _))
      have h := hD2 x y _ (Real.log (1 / ε'))
        (by rw [exp_neg_log_one_div hε, exp_neg_log_one_div hε']; linarith)
      rw [exp_neg_log_one_div hε, exp_neg_log_one_div hε'] at h
      have hk : gffKernel x y =
          Real.log (1 / ‖x - y‖) + (Real.log (normPlus x) + Real.log (normPlus y)) := by
        unfold gffKernel
        rw [one_div, Real.log_inv]
        ring
      grind
  · -- fixed-coarse-scale limit
    refine ⟨fun k x y => ∫ v, gffKernel x v ∂circleMeasure y k, ?_⟩
    intro K _ _ k _ η hη
    have hpos : 0 < Real.exp k + 1 := by positivity
    refine ⟨η / (2 * (Real.exp k + 1)), by positivity, ?_⟩
    intro ε hε hεδ x _ y _
    have h := hD3 x y (Real.log (1 / ε)) (k : ℝ)
    rw [exp_neg_log_one_div hε] at h
    simp only [log_one_div_exp_neg_eq, hCov]
    have hb : (Real.exp k + 1) * ε ≤ η / 2 := by
      refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (hεδ.trans (min_le_left _ _)) hpos.le) ?_
      field_simp
    linarith

/-- Circle averages of an equator GFF are admissible on every open chart. -/
theorem isCircleAverage_admissible
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (U : Set ℂ) (hU : IsOpen U) :
    IsAdmissibleLogRegularization P U (fun x => normPlus x ^ (-4 : ℝ)) 1
      (fun ω ε x => Xc ω x (Real.log (1 / ε))) := circleAverage_admissible_of_inputs P X Xc hXc U hU
    (fun n p => circleAverage_finite_family_jointly_gaussian P X hX Xc hXc p)
    (fun x y r s => by
      simpa only [circleKernel] using
        isCircleAverage_covariance P X hX Xc hXc x y r s)
    abs_circleKernel_sub_log_le abs_circleKernel_sub_gffKernel_le abs_circleKernel_sub_integral_gffKernel_le

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped Distributions _root_.ENNReal _root_.NNReal

/-! Direct closure consequences for circle-average witnesses. -/

/-- Every circle-average variable is the Gaussian `L²` limit of test evaluations. -/
theorem isCircleAverage_isGaussianL2Limit
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ)
    (hXc : IsCircleAverage P X Xc) (x : ℂ) (r : ℝ) :
    IsGaussianL2Limit P X (fun ω => Xc ω x r) := by
  let _ := hX
  obtain ⟨f, _, _, hf⟩ := exists_testFn_circleEnergyGap_tendsto_zero x r
  have hcomm n :
      eLpNorm (fun ω => X ω (f n) - Xc ω x r) 2 P =
        eLpNorm (fun ω => Xc ω x r - X ω (f n)) 2 P :=
    eLpNorm_sub_comm _ _ _ _
  exact ⟨hXc.2.1 x r, ⟨f, by simpa [hcomm] using hXc.2.2 x r f hf⟩⟩

/-- Cross covariance between a test evaluation and a circle average. -/
theorem isCircleAverage_cross_covariance
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ)
    (hXc : IsCircleAverage P X Xc) (x : ℂ) (r : ℝ) (f : TestFn) :
    gaussianCovariance P (fun ω => X ω f) (fun ω => Xc ω x r) = circleCross x r f := by
  obtain ⟨_, hMean⟩ := circleAverage_isGaussianProcess P X Xc hX hXc
  calc
    _ =
        covariance (fun ω => X ω f) (fun ω => Xc ω x r) P := (by
          simp only [gaussianCovariance, ProbabilityTheory.covariance,
            equatorGFF_test_integral X hX f, hMean x r]
          simp)
    _ = covariance (Xc · x r) (X · f) P := by
      rw [covariance_comm]
    _ = circleCross x r f := circleAverage_test_covariance P X Xc hX hXc x r f

/-! The finite-cutoff circle chaos has the reference measure as its expected intensity. -/

/-- At every finite circle cutoff, the expected chaos mass of a measurable set equals its
reference mass. The proof is pointwise Gaussian Wick normalization followed by Tonelli. -/
theorem regularizedGMC_lintegral_eq_reference
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ r : ℝ) (A : Set ℂ) (hA : MeasurableSet A) :
    ∫⁻ ω, regularizedGMC P Xc γ r ω A ∂P = gmcReferenceMeasure A := by
  classical
  let : IsProbabilityMeasure P := hX.1
  let V : ℂ → ℝ := fun x => ∫ ω, Xc ω x r ^ 2 ∂P
  let density : Ω × ℂ → ℝ≥0∞ := fun p => ENNReal.ofReal
    (Real.exp (γ * Xc p.1 p.2 r - γ ^ 2 / 2 * V p.2) *
      normPlus p.2 ^ (-4 : ℝ))
  let G : Ω × ℂ → ℝ≥0∞ := fun p => if p.2 ∈ A then density p else 0
  have hVmeas : Measurable V := by
    let q : ℂ → Ω → ℝ := fun x ω => Xc ω x r ^ 2
    have hq : Measurable (Function.uncurry q) := by
      have hbase :=
        (hXc.1 r).comp measurable_swap
      change Measurable (fun p : ℂ × Ω => Xc p.2 p.1 r ^ 2)
      have hEq : (fun p : ℂ × Ω => Xc p.2 p.1 r ^ 2) =
          fun p => Xc p.2 p.1 r * Xc p.2 p.1 r := by
        funext p
        ring
      rw [hEq]
      exact hbase.mul hbase
    exact hq.stronglyMeasurable.integral_prod_right.measurable
  have hfield : Measurable (fun p : Ω × ℂ => Xc p.1 p.2 r) := hXc.1 r
  have hnormPlus : Measurable normPlus := by
    exact measurable_const.max measurable_norm
  have hnormProduct : Measurable (fun p : Ω × ℂ => normPlus p.2) :=
    hnormPlus.comp measurable_snd
  have hVproduct : Measurable (fun p : Ω × ℂ => V p.2) := hVmeas.comp measurable_snd
  have hdensity : Measurable density := by
    fun_prop
  have hG : Measurable G := by
    exact Measurable.ite (hA.preimage measurable_snd) hdensity measurable_const
  have hV (x : ℂ) : gaussianVariance P (fun ω => Xc ω x r) = V x := by
    simp [V, gaussianVariance, gaussianCovariance, pow_two]
  have hwick (x : ℂ) :
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        (γ * Xc ω x r - γ ^ 2 / 2 * V x)) ∂P = 1 := by
    let p : Fin 1 → ℂ × ℝ := fun _ => (x, r)
    let Z : Ω → Fin 1 → ℝ := fun ω i => Xc ω (p i).1 (p i).2
    have hZ : IsCenteredJointlyGaussian P Z := by
      exact circleAverage_finite_family_jointly_gaussian P X hX Xc hXc p
    have hbase := wick_exponential_lintegral_expectation P Z hZ 0 γ
    simpa [Z, p, hV] using hbase
  have hsection (ω : Ω) :
      ∫⁻ x in A, density (ω, x) ∂volume = ∫⁻ x, G (ω, x) ∂volume := by
    rw [← lintegral_indicator hA]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ A <;> simp [G, hx]
  have hdensityIntegral (x : ℂ) :
      ∫⁻ ω, density (ω, x) ∂P = ENNReal.ofReal (normPlus x ^ (-4 : ℝ)) := by
    trans ∫⁻ ω, ENNReal.ofReal (Real.exp
      (γ * Xc ω x r - γ ^ 2 / 2 * V x)) *
      ENNReal.ofReal (normPlus x ^ (-4 : ℝ)) ∂P
    · apply lintegral_congr
      intro ω
      exact ENNReal.ofReal_mul (Real.exp_nonneg _)
    rw [lintegral_mul_const'' _ (by fun_prop), hwick, one_mul]
  calc
    ∫⁻ ω, regularizedGMC P Xc γ r ω A ∂P =
        ∫⁻ ω, ∫⁻ x, G (ω, x) ∂volume ∂P := by
          apply lintegral_congr
          intro ω
          rw [regularizedGMC, withDensity_apply _ hA]
          exact hsection ω
    _ = ∫⁻ x, ∫⁻ ω, G (ω, x) ∂P ∂volume := by
          rw [← lintegral_prod G hG.aemeasurable,
            lintegral_prod_symm G hG.aemeasurable]
    _ = ∫⁻ x in A, ENNReal.ofReal (normPlus x ^ (-4 : ℝ)) ∂volume := by
          rw [← lintegral_indicator hA]
          apply lintegral_congr
          intro x
          by_cases hx : x ∈ A
          · simp [G, hx, hdensityIntegral]
          · simp [G, hx]
  rw [gmcReferenceMeasure, withDensity_apply _ hA]

/-! Finite Gaussian inputs for the proofs of the GMC tilting statements. -/

/-- A centered Gaussian process restricts to a centered jointly Gaussian finite family. -/
theorem centeredJointlyGaussian_of_isGaussianProcess
    {Ω T : Type*} [MeasurableSpace Ω] [Fintype T]
    (P : Measure Ω) (Z : T → Ω → ℝ) (hZ : IsGaussianProcess Z P)
    (hMean : ∀ i, (∫ ω, Z i ω ∂P) = 0) :
    IsCenteredJointlyGaussian P (fun ω i => Z i ω) := by
  refine ⟨hZ.isProbabilityMeasure, hZ.aemeasurable, ?_⟩
  intro a
  let S : Ω → ℝ := fun ω => ∑ i, a i * Z i ω
  have hLaw : HasGaussianLaw S P := (hZ.smul a).hasGaussianLaw_fun_sum
  refine ⟨hLaw.memLp_two, ⟨(Var[S; P]).toNNReal, ?_⟩⟩
  rw [hLaw.map_eq_gaussianReal]
  rw [integral_finsetSum]
  · simp [integral_const_mul, hMean, mul_zero, Finset.sum_const_zero]
  · intro i hi
    exact (hZ.hasGaussianLaw_eval i).integrable.const_mul _

/-- Every finite family of evaluations of an equator GFF is centered jointly Gaussian. -/
theorem equatorGFF_finite_evaluations_jointly_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (f : ι → TestFn) :
    IsCenteredJointlyGaussian P (fun ω i => X ω (f i)) := centeredJointlyGaussian_of_isGaussianProcess P
    (fun i ω => X ω (f i))
    (equatorGFF_test_family_isGaussianProcess X hX f)
    (fun i => equatorGFF_test_integral X hX (f i))

/-- A finite family of GFF evaluations remains jointly Gaussian after adjoining a centered
`L²` limit of test evaluations. -/
theorem equatorGFF_finite_evaluations_with_L_jointly_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (L : Ω → ℝ)
    (hL : IsGaussianL2Limit P X L) (f : ι → TestFn) :
    IsCenteredJointlyGaussian P
      (fun (ω : Ω) (i : Option ι) => match i with
        | none => L ω
        | some j => X ω (f j)) := by
  obtain ⟨hLmem, fL, hLapprox⟩ := hL
  let _ : IsProbabilityMeasure P := hX.1
  let Z : ℕ → Option ι → Ω → ℝ := fun n i ω =>
    match i with
    | none => X ω (fL n)
    | some j => X ω (f j)
  let W : Option ι → Ω → ℝ := fun i ω =>
    match i with
    | none => L ω
    | some j => X ω (f j)
  have hApprox : ∀ i,
      Tendsto (fun n => eLpNorm (fun ω => Z n i ω - W i ω) 2 P)
        atTop (𝓝 0) := by
    intro i
    cases i with
    | none =>
        have hcomm : ∀ n,
            eLpNorm (fun ω => X ω (fL n) - L ω) 2 P =
              eLpNorm (fun ω => L ω - X ω (fL n)) 2 P := by
          intro n
          exact eLpNorm_sub_comm _ _ _ _
        simpa [Z, W, hcomm] using hLapprox
    | some j =>
        convert tendsto_const_nhds using 1
        · simp [Z, W]
  have hLimit := isGaussianProcess_of_eLpNorm_sub Z W (by
    intro n
    exact (equatorGFF_test_family_isGaussianProcess X hX
      (fun i : Option ι => match i with
        | none => fL n
        | some j => f j)).congr fun i => by
      cases i <;> rfl) (by
    intro i
    cases i with
    | none => exact hLmem
    | some j => exact equatorGFF_test_memLp X hX _) hApprox
  have hMeanL : (∫ ω, L ω ∂P) = 0 := by
    have hcomm : ∀ n,
        eLpNorm (fun ω => X ω (fL n) - L ω) 2 P =
          eLpNorm (fun ω => L ω - X ω (fL n)) 2 P := by
      intro n
      exact eLpNorm_sub_comm _ _ _ _
    exact integral_eq_zero_of_eLpNorm_sub
      (fun n => equatorGFF_test_memLp X hX (fL n)) hLmem
      (fun n => equatorGFF_test_integral X hX _) (by simpa [hcomm] using hLapprox)
  simpa only [W] using
    centeredJointlyGaussian_of_isGaussianProcess P W hLimit fun i => by
      cases i with
      | none => exact hMeanL
      | some j => exact equatorGFF_test_integral X hX _

/-! Restriction of admissible GMC limits to measurable subcharts. -/

/-- Integrating a function which vanishes off a measurable set is unchanged by restricting the
measure to that set. -/
theorem integral_restrict_eq_integral_of_zero_on_compl
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (V : Set α)
    (hV : MeasurableSet V) (g : α → ℝ)
    (hg : ∀ x, x ∉ V → g x = 0) :
    ∫ x, g x ∂μ.restrict V = ∫ x, g x ∂μ := by
  simpa using (integral_union_eq_left_of_forall (s := V)
    hV.compl hg).symm

/-- The log-regularization reference measure on a subchart is the restriction of the reference
measure on the original chart. -/
theorem logRegularizationReference_restrict_of_subset
    (U V : Set ℂ) (dens : ℂ → ℝ)
    (hV : MeasurableSet V) (hVU : V ⊆ U) :
    logRegularizationReference V dens = (logRegularizationReference U dens).restrict V := by
  rw [logRegularizationReference, logRegularizationReference,
    MeasureTheory.restrict_withDensity hV, Measure.restrict_restrict_of_subset hVU]

/-- A compactly supported continuous test whose topological support lies in `V` vanishes outside
`V`. -/
theorem boundedContinuousFunction_eq_zero_off_tsupport_subset
    (f : BoundedContinuousFunction ℂ ℝ) (V : Set ℂ)
    (hfV : tsupport f ⊆ V) :
    ∀ x, x ∉ V → f x = 0 := by
  intro x hx
  by_contra hne
  exact hx (hfV (subset_tsupport f (by assumption)))

/-- Restricting the limiting random measure to a measurable subchart preserves the admissible GMC
version property. The reference measure and every cutoff test integral restrict in the same way. -/
theorem admissibleGMCVersion_restrict_of_subset
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U V : Set ℂ) (dens : ℂ → ℝ)
    (Y : Ω → ℝ → ℂ → ℝ) (γ : ℝ) (M : Ω → Measure ℂ)
    (hM : IsAdmissibleGMCVersion P U dens Y γ M)
    (hV : MeasurableSet V) (hVU : V ⊆ U) :
    IsAdmissibleGMCVersion P V dens Y γ (fun ω => (M ω).restrict V) := by
  rcases hM with ⟨hMMeas, hMSupport, hMCompact, hMLimit⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Measure.measurable_of_measurable_coe
    intro s hs
    have hcoe : (fun ω => (M ω).restrict V s) = (M · (s ∩ V)) := by
      funext ω
      exact Measure.restrict_apply hs
    exact hcoe ▸ (Measure.measurable_coe (hs.inter hV)).comp hMMeas
  · intro ω
    simp [Measure.restrict_apply (MeasurableSet.compl hV)]
  · intro ω K hK hKV
    rw [Measure.restrict_apply hK.measurableSet,
      Set.inter_eq_left.mpr hKV]
    grind
  · intro f hfCompact hfSupport
    have hfzero := boundedContinuousFunction_eq_zero_off_tsupport_subset f V hfSupport
    have hMass (r : ℝ) (ω : Ω) :
        regularizedLogChaosTestMass P V dens Y γ r ω f =
          regularizedLogChaosTestMass P U dens Y γ r ω f := by
      rw [regularizedLogChaosTestMass, regularizedLogChaosTestMass,
        logRegularizationReference_restrict_of_subset U V dens hV hVU]
      exact integral_restrict_eq_integral_of_zero_on_compl
        _ V hV
        (fun x => f x * Real.exp (γ * Y ω (Real.exp (-r)) x - γ ^ 2 / 2 *
          ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P))
        (fun x hx => by grind)
    have hTarget (ω : Ω) :=
      integral_restrict_eq_integral_of_zero_on_compl (M ω) V hV
        f hfzero
    exact TendstoInMeasure.congr (by
      intro r
      exact Eventually.of_forall fun ω => (hMass r ω).symm) (Eventually.of_forall fun ω => (hTarget ω).symm) (hMLimit f hfCompact (hfSupport.trans hVU))

end DOZZ.Proofs

namespace DOZZ.Proofs

open MeasureTheory _root_.Set TopologicalSpace Topology
open scoped CompactlySupported _root_.ENNReal

/-! Countable locally dense compactly supported test families on an open chart. -/

/-- Every open planar chart admits a countable family of compactly supported continuous tests
which is uniformly dense on each member of a compact exhaustion of the chart. -/
theorem exists_countable_dense_admissible_tests
    (U : Set ℂ) (hU : IsOpen U) :
    ∃ K : ℕ → Set ℂ,
      (∀ n, IsCompact (K n)) ∧
      (∀ n, K n ⊆ U) ∧
      (∀ n, K n ⊆ K (n + 1)) ∧
      (⋃ n, K n) = U ∧
      (∀ L, IsCompact L → L ⊆ U → ∃ n, L ⊆ K n) ∧
      ∃ f : ℕ × ℕ → BoundedContinuousFunction ℂ ℝ,
        (∀ n m, HasCompactSupport (f (n, m)) ∧
          tsupport (f (n, m)) ⊆ K n ∧
          tsupport (f (n, m)) ⊆ U) ∧
        (∀ n (g : C(ℂ, ℝ)), HasCompactSupport g → tsupport g ⊆ K n →
          ∀ δ : ℝ, 0 < δ → ∃ m, ∀ x, ‖f (n, m) x - g x‖ < δ) := by
  classical
  let : LocallyCompactSpace (↥U) := hU.locallyCompactSpace
  let : SigmaCompactSpace (↥U) := inferInstance
  let E : CompactExhaustion (↥U) := CompactExhaustion.choice (↥U)
  let K : ℕ → Set ℂ := fun n => Subtype.val '' E n
  have hKcompact (n : ℕ) := (E.isCompact n).image continuous_subtype_val
  have hKU (n : ℕ) : K n ⊆ U := by
    rintro x ⟨y, hy, rfl⟩
    exact y.property
  have hKmono (n : ℕ) : K n ⊆ K (n + 1) := by
    exact Set.image_mono (E.subset_succ n)
  have hKcover : (⋃ n, K n) = U := by
    ext x
    constructor
    · intro hx
      rcases mem_iUnion.mp hx with ⟨n, hx⟩
      grind
    · intro hx
      obtain ⟨n, hn⟩ := E.exists_mem ⟨x, hx⟩
      apply mem_iUnion.mpr
      grind
  have hKcofinal (L : Set ℂ) (hL : IsCompact L) (hLU : L ⊆ U) :
      ∃ n, L ⊆ K n := by
    let j : L → ↥U := fun x => ⟨x.1, hLU x.2⟩
    have hj : Continuous j := by fun_prop
    let S : Set (↥U) := {y | (y : ℂ) ∈ L}
    have hSc : IsCompact S := by
      rw [← show Set.range j = S by
        ext y
        constructor
        · grind
        · intro hy
          refine ⟨⟨y.1, hy⟩, ?_⟩
          exact Subtype.ext rfl]
      let : CompactSpace L := isCompact_iff_compactSpace.mp hL
      exact isCompact_range hj
    obtain ⟨n, hn⟩ := E.exists_superset_of_isCompact hSc
    refine ⟨n, ?_⟩
    intro x hx
    refine ⟨⟨x, hLU hx⟩, hn (show ⟨x, hLU hx⟩ ∈ S from hx), rfl⟩
  let S : ℕ → Set C(ℂ, ℝ) := fun n =>
    {g | HasCompactSupport g ∧ tsupport g ⊆ K n}
  let R : (n : ℕ) → Set C(↑(K n), ℝ) := fun n =>
    Set.range fun g : ↥(S n) => g.1.restrict (K n)
  have hRsep (n : ℕ) : SeparableSpace (↥(R n)) := by
    have : CompactSpace (↑(K n)) := isCompact_iff_compactSpace.mp (hKcompact n)
    have : SecondCountableTopology (↑(K n)) := inferInstance
    have : PseudoMetricSpace C(↑(K n), ℝ) := inferInstance
    have : SecondCountableTopology C(↑(K n), ℝ) := inferInstance
    have : SecondCountableTopology (↥(R n)) := inferInstance
    infer_instance
  have hRnonempty (n : ℕ) : Nonempty (↥(R n)) := by
    refine ⟨⟨0, ?_⟩⟩
    refine ⟨⟨0, ?_⟩, ?_⟩
    · change _ ∧ _
      simp [HasCompactSupport]
    · rfl
  let seq : (n : ℕ) → ℕ → ↥(R n) := fun n => by
    letI : SeparableSpace (↥(R n)) := hRsep n
    letI : Nonempty (↥(R n)) := hRnonempty n
    exact TopologicalSpace.denseSeq _
  have hseq (n : ℕ) : DenseRange (seq n) := by
    let : SeparableSpace (↥(R n)) := hRsep n
    let : Nonempty (↥(R n)) := hRnonempty n
    exact TopologicalSpace.denseRange_denseSeq _
  let source : (n m : ℕ) → ↥(S n) :=
    fun n m => Classical.choose (Set.mem_range.mp (seq n m).property)
  have hsource (n m : ℕ) := by
    exact Classical.choose_spec (Set.mem_range.mp (seq n m).property)
  let test : ℕ × ℕ → BoundedContinuousFunction ℂ ℝ := fun nm =>
    ((⟨(source nm.1 nm.2).1, (source nm.1 nm.2).property.1⟩ :
      C_c(ℂ, ℝ)).toBoundedContinuousFunction)
  have htestSupport (n m : ℕ) :
      HasCompactSupport (test (n, m)) ∧
        tsupport (test (n, m)) ⊆ K n ∧
        tsupport (test (n, m)) ⊆ U := by
    refine ⟨(source n m).property.1, ?_, ?_⟩
    · exact (source n m).property.2
    · exact (source n m).property.2.trans (hKU n)
  have hdense (n : ℕ) (g : C(ℂ, ℝ))
      (hg : HasCompactSupport g) (hgs : tsupport g ⊆ K n)
      (δ : ℝ) (hδ : 0 < δ) :
      ∃ m, ∀ x, ‖test (n, m) x - g x‖ < δ := by
    let : CompactSpace (↑(K n)) := isCompact_iff_compactSpace.mp (hKcompact n)
    let : SecondCountableTopology (↑(K n)) := inferInstance
    let : PseudoMetricSpace C(↑(K n), ℝ) := inferInstance
    let : SecondCountableTopology C(↑(K n), ℝ) := inferInstance
    let : SecondCountableTopology (↥(R n)) := inferInstance
    let : PseudoMetricSpace (↥(R n)) := inferInstance
    let target := g.restrict (K n)
    let targetR : ↥(R n) := ⟨target, ⟨⟨g, ⟨hg, hgs⟩⟩, rfl⟩⟩
    obtain ⟨q, hq, hdist⟩ := (Metric.mem_closure_iff.mp (hseq n targetR)) δ hδ
    obtain ⟨m, rfl⟩ := hq
    refine ⟨m, ?_⟩
    intro x
    by_cases hx : x ∈ K n
    · have hpoint := ContinuousMap.dist_apply_le_dist
        (f := target) (g := (seq n m).1) ⟨x, hx⟩
      have hsourceval :=
        congrArg (· ⟨x, hx⟩) (hsource n m)
      conv_lhs => rhs; lhs; equals (seq n m).1 ⟨x, hx⟩ => assumption
      rw [(dist_eq_norm _ _).symm]
      exact lt_of_eq_of_lt (dist_comm _ _) (lt_of_le_of_lt hpoint (by
        exact hdist))
    · have hgzero : g x = 0 := image_eq_zero_of_notMem_tsupport
        (fun hx' => hx (hgs hx'))
      have hsourcezero : (test (n, m)) x = 0 :=
        image_eq_zero_of_notMem_tsupport
          (fun hx' => hx ((source n m).property.2 hx'))
      simpa [hgzero, hsourcezero] using hδ
  refine ⟨K, hKcompact, hKU, hKmono, hKcover, hKcofinal, test, ?_, ?_⟩
  · assumption
  · assumption

/-! Countable dense compact tests determine locally finite measures carried by an open chart. -/

/-- A countable family of locally dense compactly supported tests determines locally finite
measures carried by an open planar chart. -/
theorem admissible_countable_tests_determine_chart_measures
    (U : Set ℂ) (hU : IsOpen U) (μ ν : Measure ℂ)
    (hμsupp : μ Uᶜ = 0) (hνsupp : ν Uᶜ = 0)
    (hμfin : ∀ K : Set ℂ, IsCompact K → K ⊆ U → μ K < ∞)
    (hνfin : ∀ K : Set ℂ, IsCompact K → K ⊆ U → ν K < ∞)
    (K : ℕ → Set ℂ)
    (hKcompact : ∀ n, IsCompact (K n)) (hKU : ∀ n, K n ⊆ U)
    (hKcofinal : ∀ L, IsCompact L → L ⊆ U → ∃ n, L ⊆ K n)
    (f : ℕ × ℕ → BoundedContinuousFunction ℂ ℝ)
    (hfK : ∀ n m, HasCompactSupport (f (n, m)) ∧
      tsupport (f (n, m)) ⊆ K n)
    (hdense : ∀ n (g : C(ℂ, ℝ)), HasCompactSupport g → tsupport g ⊆ K n →
      ∀ δ : ℝ, 0 < δ → ∃ m, ∀ x, ‖f (n, m) x - g x‖ < δ)
    (hfamily : ∀ n m, ∫ x, f (n, m) x ∂μ = ∫ x, f (n, m) x ∂ν) :
    μ = ν := by
  have : LocallyCompactSpace (↥U) := hU.locallyCompactSpace
  have : SigmaCompactSpace (↥U) := inferInstance
  have : BorelSpace (↥U) := inferInstance
  let μU : Measure (↥U) := μ.comap Subtype.val
  let νU : Measure (↥U) := ν.comap Subtype.val
  let e := MeasurableEmbedding.subtype_coe hU.measurableSet
  have hμUfinite : IsFiniteMeasureOnCompacts μU := by
    constructor
    intro S hS
    rw [e.comap_apply]
    apply hμfin (Subtype.val '' S) (hS.image continuous_subtype_val)
    rintro x ⟨y, hy, rfl⟩
    exact y.property
  have hνUfinite : IsFiniteMeasureOnCompacts νU := by
    constructor
    intro S hS
    rw [e.comap_apply]
    apply hνfin (Subtype.val '' S) (hS.image continuous_subtype_val)
    rintro x ⟨y, hy, rfl⟩
    exact y.property
  have : IsFiniteMeasureOnCompacts μU := hμUfinite
  have : IsFiniteMeasureOnCompacts νU := hνUfinite
  have : μU.Regular := inferInstance
  have : νU.Regular := inferInstance
  have hUintegrals : ∀ g : C_c(↥U, ℝ), ∫ x, g x ∂μU = ∫ x, g x ∂νU := by
    intro g
    let gext := Subtype.val.extend g 0
    have hgextval (x : ↥U) : gext x = g x := by
      simp [gext]
    have hgextCont :=
      HasCompactSupport.continuous_extend_zero hU g.continuous g.hasCompactSupport'
    have hgextCompact :=
      g.hasCompactSupport'.extend_zero continuous_subtype_val
    have hgextSupport : tsupport gext ⊆ U := by
      exact (g.hasCompactSupport'.tsupport_extend_zero_subset continuous_subtype_val).trans
        (by simp)
    let gC : C(ℂ, ℝ) := ⟨gext, hgextCont⟩
    obtain ⟨n, hgnK⟩ := hKcofinal (tsupport gext) hgextCompact.isCompact hgextSupport
    let W : Set (↥U) := Subtype.val ⁻¹' K n
    have hWcompact : IsCompact W := by
      have : CompactSpace (↥(K n)) := isCompact_iff_compactSpace.mp (hKcompact n)
      let j : ↥(K n) → ↥U := fun x => ⟨x.1, hKU n x.2⟩
      have hrange : Set.range j = W := by
        ext x
        constructor
        · rintro ⟨y, rfl⟩
          exact y.2
        · intro hx
          refine ⟨⟨x.1, hx⟩, ?_⟩
          exact Subtype.ext rfl
      exact hrange.symm ▸ isCompact_range (by fun_prop)
    have hWμ : μU W < ∞ := by
      rw [e.comap_apply]
      have himage : Subtype.val '' W = K n := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact hy
        · intro hx
          exact ⟨⟨x, hKU n hx⟩, hx, rfl⟩
      exact himage ▸ hμfin _ (hKcompact n) (hKU n)
    have hWν : νU W < ∞ := by
      rw [e.comap_apply]
      have himage : Subtype.val '' W = K n := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact hy
        · intro hx
          exact ⟨⟨x, hKU n hx⟩, hx, rfl⟩
      exact himage ▸ hνfin _ (hKcompact n) (hKU n)
    let gCc : C_c(ℂ, ℝ) := ⟨gC, hgextCompact⟩
    let qg := gCc.toBoundedContinuousFunction
    have hqgSupport : tsupport qg ⊆ U := by
      exact hgextSupport
    have hqgOnU (x : ↥U) : qg x = g x := by
      change gC _ = _
      simpa [gC] using hgextval x
    have hlift (lam : Measure ℂ) (lamU : Measure (↥U))
        (hlam : lamU = lam.comap Subtype.val) (q : BoundedContinuousFunction ℂ ℝ)
        (hq : tsupport q ⊆ U) :
        ∫ x : ↥U, q x ∂lamU = ∫ x, q x ∂lam := by
      rw [hlam, integral_subtype_comap hU.measurableSet]
      exact integral_restrict_eq_integral_of_zero_on_compl lam U hU.measurableSet q
        (boundedContinuousFunction_eq_zero_off_tsupport_subset q U hq)
    have hfamilyU (m : ℕ) :
        ∫ x : ↥U, f (n, m) x ∂μU = ∫ x : ↥U, f (n, m) x ∂νU := by
      refine Eq.trans (hlift μ μU rfl _ ((hfK n m).2.trans (hKU n))) ?_
      exact Eq.trans (hfamily n m) (hlift ν νU rfl _ ((hfK n m).2.trans (hKU n))).symm
    have hclose (lamU : Measure (↥U)) (hlamfin : IsFiniteMeasureOnCompacts lamU)
        (hlamW : lamU W < ∞) (q : BoundedContinuousFunction ℂ ℝ)
        (hqK : tsupport q ⊆ K n) (δ : ℝ) (hδ : 0 < δ)
        (happrox : ∀ x, ‖q x - gC x‖ < δ) :
        ‖∫ x : ↥U, g x ∂lamU - ∫ x : ↥U, q x ∂lamU‖ ≤ δ * lamU.real W := by
      have : IsFiniteMeasureOnCompacts lamU := hlamfin
      have hgint : Integrable g lamU :=
        g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport'
      have hqUzero : ∀ x, x ∉ W → q x = 0 := by
        intro x hx
        have hxK := hx
        exact image_eq_zero_of_notMem_tsupport (fun hs => hxK (hqK hs))
      have hqint : Integrable (fun x : ↥U => q x) lamU :=
        (q.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hWcompact
          (Function.support_subset_iff'.mpr fun x hx => hqUzero x hx))
      let d : ↥U → ℝ := fun x => g x - q x
      have hdcont : Continuous d := by fun_prop
      have hdzero : ∀ x, x ∉ W → d x = 0 := by
        intro x hxW
        have hxK := hxW
        have hgzero : g x = 0 := by
          rw [← hgextval x]
          exact image_eq_zero_of_notMem_tsupport (fun hs => hxK (hgnK hs))
        simp [d, hgzero, image_eq_zero_of_notMem_tsupport (fun hs => hxK (hqK hs))]
      have hdint : Integrable d lamU := hdcont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hWcompact
        (Function.support_subset_iff'.mpr hdzero))
      have hconstOn : IntegrableOn (fun _ => δ) W lamU :=
        integrableOn_const hlamW.ne
      have hbound : ∀ x, ‖d x‖ ≤ W.indicator (fun _ => δ) x := by
        intro x
        by_cases hx : x ∈ W
        · simp [Set.indicator, hx, d]
          have h := happrox x.1
          rw [show gC x.1 = g x by exact hgextval x] at h
          rw [abs_sub_comm]
          exact h.le
        · simp [Set.indicator, hx, hdzero]
      have hmono := integral_mono hdint.norm (hconstOn.integrable_indicator hWcompact.measurableSet) hbound
      calc
        ‖∫ x : ↥U, g x ∂lamU - ∫ x : ↥U, q x ∂lamU‖ = ‖∫ x : ↥U, d x ∂lamU‖ := by
          rw [integral_sub hgint hqint]
        _ ≤ ∫ x : ↥U, ‖d x‖ ∂lamU := norm_integral_le_integral_norm _
        _ ≤ ∫ x : ↥U, W.indicator (fun _ => δ) x ∂lamU := hmono
        _ = δ * lamU.real W := by
          rw [integral_indicator_const δ (by
            exact (hKcompact n).isClosed.measurableSet.preimage continuous_subtype_val.measurable)]
          ring
    have hpoint (lamU : Measure (↥U)) (hlamfin : IsFiniteMeasureOnCompacts lamU)
        (hlamW : lamU W < ∞) (δ : ℝ) (hδ : 0 < δ) :
        ∀ m, (∀ x, ‖f (n, m) x - gC x‖ < δ) →
          ‖∫ x : ↥U, g x ∂lamU - ∫ x : ↥U, f (n, m) x ∂lamU‖ ≤ δ * lamU.real W := by
      intro m happrox
      exact hclose lamU hlamfin hlamW _ (hfK n m).2 δ hδ happrox
    let Mμ := μU.real W
    let Mν := νU.real W
    by_contra hne
    have hD := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let δ : ℝ := ‖(∫ x : ↥U, g x ∂μU) - ∫ x : ↥U, g x ∂νU‖ /
      (2 * (Mμ + Mν + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨m, happrox⟩ := hdense n gC hgextCompact hgnK δ hδ
    have hνclose :
        ‖∫ x : ↥U, g x ∂νU - ∫ x : ↥U, f (n, m) x ∂νU‖ ≤ δ * Mν := by
      exact hpoint νU hνUfinite hWν δ hδ m happrox
    have hDle :
        ‖(∫ x : ↥U, g x ∂μU) - ∫ x : ↥U, g x ∂νU‖ ≤ δ * Mμ + δ * Mν := by
      conv_lhs => arg 1; equals ((∫ x : ↥U, g x ∂μU) - ∫ x : ↥U, f (n, m) x ∂μU) +
        ((∫ x : ↥U, f (n, m) x ∂νU) - ∫ x : ↥U, g x ∂νU) =>
        rw [hfamilyU m]
        ring
      refine le_trans (norm_add_le _ _) ?_
      apply add_le_add (hpoint μU hμUfinite hWμ δ hδ m happrox)
      simpa [norm_sub_rev] using hνclose
    have hfactor : (Mμ + Mν) / (2 * (Mμ + Mν + 1)) < 1 := by
      apply (div_lt_one (by positivity)).2
      nlinarith
    have hsmall : δ * Mμ + δ * Mν <
        ‖(∫ x : ↥U, g x ∂μU) - ∫ x : ↥U, g x ∂νU‖ := by
      refine lt_of_lt_of_eq (b := ‖(∫ x : ↥U, g x ∂μU) - ∫ x : ↥U, g x ∂νU‖ * 1) ?_ ?_
      · refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left hfactor hD)
        ring
      ring
    exact (not_lt_of_ge hDle) hsmall
  have hμrestrict := Measure.restrict_eq_self_of_ae_mem (by
    exact hμsupp)
  have hνrestrict := Measure.restrict_eq_self_of_ae_mem (by
    exact hνsupp)
  have hrange : Set.range (Subtype.val : ↥U → ℂ) = U := by
    ext x
    constructor
    · simp
    · simp
  have hmapμ : μU.map Subtype.val = μ.restrict U := by
    rw [e.map_comap, hrange]
  refine Eq.trans hμrestrict.symm ?_
  refine Eq.trans hmapμ.symm ?_
  rw [congrArg (fun lam : Measure (↥U) => lam.map Subtype.val) <|
    Measure.ext_of_integral_eq_on_compactlySupported hUintegrals]
  refine Eq.trans ?_ hνrestrict
  rw [e.map_comap, hrange]

end DOZZ.Proofs
