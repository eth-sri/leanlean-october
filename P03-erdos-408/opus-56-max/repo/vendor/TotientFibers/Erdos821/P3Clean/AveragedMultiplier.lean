module

public import Erdos821.P3Clean.IdealMultiplier

/-! Averages of local multiplier magnitudes suffice for the ideal Schur estimate. -/

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem idealMultiplierRaw_norm_le_average (A : Model F P J m) (theta delta)
    (w : Fin A.patternCount → P.BigLabels (J + F.ell) → P.BigLabels (J + F.ell) → P.BigAux J → ℂ)
    (hw : ∀ v a b, ∑ u : P.BigAux J, (A.pattern v).bigAuxMass u * ‖w v a b u‖ ≤ delta)
    (a b : P.BigLabels (J + F.ell)) :
    ‖idealMultiplierRaw A theta w a b‖ ≤
      ∑ v : Fin A.patternCount, delta * patternAmplitude A v *
        if (A.pattern v).matchesBig a b then (A.pattern v).freshMass b else 0 := by
  unfold idealMultiplierRaw
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro v _
  by_cases h : (A.pattern v).matchesBig a b
  · simp only [ite_eq_left h]
    calc
      _ ≤ _ := norm_sum_le _ _
      _ ≤ ∑ u : P.BigAux J, (A.pattern v).bigAuxMass u * ‖w v a b u‖ *
          (patternAmplitude A v * (A.pattern v).freshMass b) := by
        apply Finset.sum_le_sum
        intro u _
        have hu := bigAuxMass_nonneg (A.pattern v) u
        have hf := freshMass_nonneg (A.pattern v) b
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hu, abs_of_nonneg hf, imaginaryPower_norm, phase_norm, mul_one]
        have hh := mul_le_mul_of_nonneg_left (coefficient_norm_le_amplitude A v a b u)
          (mul_nonneg (mul_nonneg hu hf) (norm_nonneg (w v a b u)))
        linarith
      _ = (∑ u : P.BigAux J, (A.pattern v).bigAuxMass u * ‖w v a b u‖) *
          (patternAmplitude A v * (A.pattern v).freshMass b) := by rw [Finset.sum_mul]
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right (hw v a b)
          (mul_nonneg (patternAmplitude_nonneg A v) (freshMass_nonneg (A.pattern v) b))
      _ = _ := by ring
  · simp only [ite_eq_right h, Finset.sum_const_zero, norm_zero, mul_zero, le_refl]
