/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.SharpMoments.InverseRecursion
public import DOZZ.GMC.SharpMoments.LaplaceApriori
public import DOZZ.GMC.SharpMoments.LaplaceBase
public import DOZZ.GMC.SharpMoments.QuadraticRecursion
public import DOZZ.GMC.SharpMoments.StretchedTailMoment

/-! # Inverse moments of the reference mass, uniformly in the cutoff -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- Given the two-branch inequality at every fine cutoff, every inverse moment of the cutoff mass
of the reference disk is bounded uniformly in the cutoff. -/
theorem regularizedGMC_reference_inverse_moment_uniform_of_twoBranch
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (C : ℝ≥0) (hC : 0 < C)
    (h2B : ∀ r : ℝ, Real.log 4 + 1 ≤ r → ∀ x : ℝ,
      cutoffLaplace P Xc γ r (Metric.ball 0 (1 / 8)) x ≤
        ∫ ξ, cutoffLaplace P Xc γ r (Metric.ball invSubCenterLeft (1 / 4 * (1 / 8)))
            (x + γ * ξ - γ ^ 2 * C / 2) *
          cutoffLaplace P Xc γ r (Metric.ball invSubCenterRight (1 / 4 * (1 / 8)))
            (x + γ * ξ - γ ^ 2 * C / 2) ∂gaussianReal 0 C)
    (q : ℝ) (hq : 0 < q) :
    ∃ K : ℝ, ∀ r : ℝ, 0 ≤ r →
      ∫⁻ ω, (regularizedGMC P Xc γ r ω (Metric.ball 0 (1 / 8))) ^ (-q) ∂P ≤ ENNReal.ofReal K := by
  let _ : IsProbabilityMeasure P := hX.1
  set D : Set ℂ := Metric.ball (0 : ℂ) (1 / 8)
  have hDmeas : MeasurableSet D := Metric.isOpen_ball.measurableSet
  let G : ℝ → ℝ := fun x => ⨆ r : Set.Ici (0 : ℝ), cutoffLaplace P Xc γ r D x
  have hleG (r : ℝ) (hr : 0 ≤ r) (x : ℝ) : cutoffLaplace P Xc γ r D x ≤ G x :=
    le_ciSup ⟨1, by rintro _ ⟨s, rfl⟩; exact cutoffLaplace_le_one P X hX Xc γ s D x⟩ ⟨r, hr⟩
  have hG0 (x : ℝ) : 0 ≤ G x := (cutoffLaplace_nonneg P Xc γ 0 D x).trans (hleG 0 le_rfl x)
  have hGanti : Antitone G := fun x y hxy => ciSup_le fun r =>
    (cutoffLaplace_antitone P X hX Xc hXc γ r D hDmeas hxy).trans (hleG r r.2 x)
  obtain ⟨π₀, hπ₀, hPZ⟩ := cutoffLaplace_apriori P X hX Xc hXc γ hγ hγ2 (1 / 8) (by norm_num) (by norm_num)
  set π : ℝ := min π₀ 1; set ε : ℝ := π / 4
  have hπ : 0 < π := lt_min hπ₀ one_pos
  have hεpos : 0 < ε := by positivity
  set h₀ : ℝ := (1 / 2) * (gmcReferenceMeasure D).toReal
  have hh₀pos : 0 < h₀ := mul_pos (by norm_num) (ENNReal.toReal_pos
    (gmc_reference_ball_intensity_pos (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num)).ne'
    (ne_top_of_le_ne_top gmcReferenceMeasure_univ_ne_top (measure_mono (Set.subset_univ _))))
  obtain ⟨A₂, c₂, hc₂, hbase⟩ := cutoffLaplace_le_gaussian_bounded_cutoff P X hX Xc hXc γ hγ
    (1 / 8) (Real.log 4 + 1) (by norm_num) (by norm_num) (by positivity)
  set a : ℝ := 2 * Real.log (1 / 4) + γ ^ 2 / 2 * Real.log (1 / 4) - γ ^ 2 * C / 2
  set c₀ : ℝ := -a
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hCr : (0 : ℝ) < C := hC
  set k₁ : ℝ := 1 / (128 * γ ^ 2 * C); set k₂ : ℝ := 1 / (64 * γ ^ 2 * Real.log 4)
  set c : ℝ := min c₂ (min k₁ k₂); set A : ℝ := 1 + (1 + 1 / ε) + |A₂|
  have hc : 0 < c := lt_min hc₂ (lt_min (by positivity) (by positivity))
  have hA : 0 ≤ A := by positivity
  have hrec (x : ℝ) (hx : 0 ≤ x) : G x ≤ A * Real.exp (-c * x ^ 2) + (1 + ε) * G (3 / 4 * x - c₀) ^ 2 := by
    have hdec (k : ℝ) (hk : c ≤ k) : Real.exp (-k * x ^ 2) ≤ Real.exp (-c * x ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])
    refine ciSup_le fun ⟨r, hr⟩ => ?_
    by_cases hrbig : Real.log 4 + 1 ≤ r
    · have hstep := cutoffLaplace_recursion_step P X hX γ hγ Xc hXc C hC r hrbig (h2B r hrbig) ε hεpos x hx
      have h1 : Real.exp (-x ^ 2 / (128 * γ ^ 2 * C)) ≤ Real.exp (-c * x ^ 2) := by
        rw [show -x ^ 2 / (128 * γ ^ 2 * C) = -k₁ * x ^ 2 by dsimp [k₁]; ring]
        exact hdec k₁ ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : Real.exp (-x ^ 2 / (64 * γ ^ 2 * Real.log 4)) ≤ Real.exp (-c * x ^ 2) := by
        rw [show -x ^ 2 / (64 * γ ^ 2 * Real.log 4) = -k₂ * x ^ 2 by dsimp [k₂]; ring]
        exact hdec k₂ ((min_le_right _ _).trans (min_le_right _ _))
      have h3 : cutoffLaplace P Xc γ (r - Real.log 4) D (3 / 4 * x + a) ^ 2 ≤ G (3 / 4 * x - c₀) ^ 2 := by
        rw [show 3 / 4 * x - c₀ = 3 / 4 * x + a by dsimp [c₀]; ring]
        exact pow_le_pow_left₀ (cutoffLaplace_nonneg P Xc γ _ D _) (hleG _ (by linarith) _) 2
      have : 0 ≤ 1 / ε := by positivity
      calc _ ≤ Real.exp (-c * x ^ 2) + (1 + 1 / ε) * Real.exp (-c * x ^ 2) + (1 + ε) * G (3 / 4 * x - c₀) ^ 2 := by
            linarith [hstep, mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 + 1 / ε),
              mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1 + ε)]
        _ ≤ _ := by dsimp [A]; nlinarith [abs_nonneg A₂, Real.exp_pos (-c * x ^ 2)]
    · have hb := hbase r hr (le_of_not_ge hrbig) x hx
      have hA2 : A₂ * Real.exp (-c₂ * x ^ 2) ≤ |A₂| * Real.exp (-c * x ^ 2) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_left (hdec c₂ (min_le_left _ _)) (abs_nonneg _))
      have : 0 ≤ 1 / ε := by positivity
      have : 0 ≤ (1 + ε) * G (3 / 4 * x - c₀) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      dsimp [A]; nlinarith [Real.exp_pos (-c * x ^ 2)]
  have hdecay : Tendsto (fun x : ℝ => A * Real.exp (-c * x ^ 2)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp <|
      (tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (n := 2) two_ne_zero).const_mul_atTop hc)).congr
        fun x => by simp [neg_mul]).const_mul A
  have hsmall : ∀ᶠ x in atTop, G x ≤ 1 - π / 2 := by
    have hlim : Tendsto (fun x : ℝ => Real.exp (-(Real.exp x) * h₀)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp <|
        (tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.atTop_mul_const hh₀pos)).congr
          fun x => by simp [neg_mul]
    filter_upwards [hlim.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < π / 2))] with x hx
    exact ciSup_le fun ⟨r, hr⟩ => by linarith [hPZ r hr x, min_le_left π₀ 1]
  have hGlim : Tendsto G atTop (𝓝 0) :=
    quadRec_tendsto_zero G (fun x => A * Real.exp (-c * x ^ 2)) hGanti hG0 (3 / 4) c₀ (1 + ε)
      0 (1 - π / 2) (by norm_num) (by linarith) (by dsimp [ε]; nlinarith) hdecay hrec hsmall
  obtain ⟨C', d, β, hd, hβ, hstretch⟩ := quadRec_stretched_exp G hGanti hG0 hGlim (3 / 4) c₀ A
    (1 + ε) c 0 (by norm_num) (by norm_num) hA (by linarith) hc hrec
  obtain ⟨K, hK⟩ := lintegral_rpow_neg_le_of_stretched_tail (Real.exp 1 * C') d β q hd hβ hq
  refine ⟨K, fun r hr => hK P (fun ω => regularizedGMC P Xc γ r ω D)
    ((Measure.measurable_coe hDmeas).comp (regularizedGMC_measurable P X hX Xc hXc γ r)).aemeasurable fun x hx => ?_⟩
  calc P {ω | regularizedGMC P Xc γ r ω D ≤ ENNReal.ofReal (Real.exp (-x))}
      ≤ P {ω | (regularizedGMC P Xc γ r ω D).toReal ≤ Real.exp (-x)} :=
        measure_mono fun _ hω => ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hω
    _ ≤ ENNReal.ofReal (Real.exp 1 * cutoffLaplace P Xc γ r D x) :=
        measure_toReal_le_le_exp_mul_laplace P _
          (measurable_regularizedGMC_apply_toReal P X hX Xc hXc γ r D hDmeas) (fun _ => ENNReal.toReal_nonneg) x
    _ ≤ ENNReal.ofReal (Real.exp 1 * C' * Real.exp (-d * x ^ β)) := ENNReal.ofReal_le_ofReal <| by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((hleG r hr x).trans (hstretch x hx)) (Real.exp_pos 1).le

end DOZZ.Proofs
