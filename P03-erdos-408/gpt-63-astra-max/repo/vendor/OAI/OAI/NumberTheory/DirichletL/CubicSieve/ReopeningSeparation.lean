module

public import OAI.NumberTheory.DirichletL.CubicSieve.ReopenedFibers

@[expose] public noncomputable section

namespace OAI.CanonicalCubeSeparation
open MeasureTheory
open scoped Topology FourierTransform SchwartzMap Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff
open FourierBridge JointLogSeparation FirstPassCubeLabels

def columnWindowRadius (a b : ℝ) : ℝ := |Real.log a| + |Real.log b| + 3

lemma columnWindowRadius_nonneg (a b : ℝ) : 0 ≤ columnWindowRadius a b := by
  unfold columnWindowRadius
  positivity

section
variable (W : ℝ → ℂ) (a b : ℝ) (ha : 0 < a) (hs : Function.support W ⊆ Set.Icc a b)
  (hW : ContDiff ℝ ∞ W)

def sourceLogProfile : 𝒮ℂ := by
  have hc : HasCompactSupport fun u : ℝ => W <| Real.exp u := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (Real.log a) <| Real.log b) isCompact_Icc
    intro u hu
    have hm := hs hu
    constructor
    · simpa only [Real.log_exp] using Real.log_le_log ha hm.1
    · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos u) hm.2
  exact hc.toSchwartzMap <| hW.comp Real.contDiff_exp

@[simp] lemma sourceLogProfile_apply (u : ℝ) :
    sourceLogProfile W a b ha hs hW u = W (Real.exp u) := rfl

def reopeningCoefficient : 𝒮ℂ :=
  𝓕 <| sourceLogProfile W a b ha hs hW

end

section
variable (t ξ : ℝ)

def cubeFrequencyFactor : ℂ :=
  (Real.exp <| t/2 : ℂ) * logPhase ξ (3*t)

@[simp] lemma cubeFrequencyFactor_norm :
    ‖cubeFrequencyFactor t ξ‖ = Real.exp (t/2) := by
  simp only [cubeFrequencyFactor, norm_mul, logPhase_norm, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos <| Real.exp_pos _]

lemma cubeFrequencyFactor_bound (ht : t ≤ 1) :
    ‖cubeFrequencyFactor t ξ‖ ≤ Real.exp (1/2) := by
  rw [cubeFrequencyFactor_norm]
  gcongr

end

lemma active_column_window (W : ℝ → ℂ) (a b : ℝ) (ha : 0 < a)
    (hs : Function.support W ⊆ Set.Icc a b) (t u : ℝ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hWu : W (Real.exp <| u+3*t) ≠ 0) :
    |u| ≤ columnWindowRadius a b := by
  have hab := hs hWu
  have hlo : Real.log a ≤ u+3*t := by
    simpa only [Real.log_exp] using Real.log_le_log ha hab.1
  have hhi : u+3*t ≤ Real.log b := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hab.2
  unfold columnWindowRadius
  grind

lemma reopening_integrable (b V : 𝒮ℂ) (t u : ℝ) :
    Integrable fun ξ : ℝ => b ξ * cubeFrequencyFactor t ξ * frequencyTwist V ξ u := by
  have hi : Integrable fun ξ : ℝ =>
      b ξ * ((Real.exp <| t/2 : ℂ) * logPhase ξ (3*t) * (logPhase ξ u * V u)) := by
    apply b.integrable.mul_bdd (c := Real.exp (t/2) * ‖V u‖)
    · exact logPhase_continuous_left (3*t) |>.const_mul _ |>.mul
        (logPhase_continuous_left u |>.mul_const _) |>.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun ξ => by
        simp only [norm_mul, logPhase_norm, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos <| Real.exp_pos _, one_mul, mul_one, le_refl]
  convert hi using 1
  funext ξ
  rw [frequencyTwist_apply]
  unfold cubeFrequencyFactor
  ring

theorem reopening_separation_with_window (W : ℝ → ℂ) (a b : ℝ) (ha : 0 < a)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W)
    (V : 𝒮ℂ) (hV : ∀ u, |u| ≤ columnWindowRadius a b → V u = 1)
    (t u : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (Real.exp <| t/2 : ℂ) * W (Real.exp <| u+3*t) =
      ∫ ξ : ℝ, reopeningCoefficient W a b ha hs hW ξ *
        cubeFrequencyFactor t ξ * frequencyTwist V ξ u := by
  have hwindow : V u * W (Real.exp <| u+3*t) = W (Real.exp <| u+3*t) := by
    by_cases hz : W (Real.exp <| u+3*t) = 0
    · simp [hz]
    · rw [hV u <| active_column_window W a b ha hs t u ht hz, one_mul]
  have hinv := schwartz_phase_inversion
    (sourceLogProfile W a b ha hs hW) <| u+3*t
  change W (Real.exp <| u+3*t) =
    ∫ ξ : ℝ, logPhase ξ (u+3*t) * reopeningCoefficient W a b ha hs hW ξ at hinv
  calc
    _ = (Real.exp <| t/2 : ℂ) * V u * W (Real.exp <| u+3*t) := by
      rw [mul_assoc, hwindow]
    _ = ∫ ξ : ℝ, (Real.exp <| t/2 : ℂ) * V u *
        (logPhase ξ (u+3*t) * reopeningCoefficient W a b ha hs hW ξ) := by
      rw [hinv, integral_const_mul]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with ξ
      rw [logPhase_add, frequencyTwist_apply]
      unfold cubeFrequencyFactor
      ring

end OAI.CanonicalCubeSeparation
