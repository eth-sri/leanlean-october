module

public import Mathlib.NumberTheory.GaussSum
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeGauss
open scoped Classical

variable {F : Type*} [Field F] [Fintype F]

section
variable (ξ : MulChar F ℂ) (ψ : AddChar F ℂ)

def frequencyGauss (h : F) : ℂ :=
  ∑ v : F, ξ v * ψ (h * v)

theorem frequencyGauss_nonzero {h : F} (hh : h ≠ 0) :
    frequencyGauss ξ ψ h = ξ⁻¹ h * gaussSum ξ ψ := gaussSum_mulShift_eq ξ ψ <| Units.mk0 h hh

end

theorem frequencyGauss_principal (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (h : F) :
    frequencyGauss 1 ψ h = if h = 0 then (Nat.card Fˣ : ℂ) else -1 := by
  classical
  by_cases hh : h = 0
  · subst h
    simpa [frequencyGauss, Nat.card_eq_fintype_card] using
      (MulChar.sum_one_eq_card_units (R := F) (R' := ℂ))
  · rw [ite_eq_right hh, frequencyGauss_nonzero _ ψ hh, inv_one,
      MulChar.one_apply <| isUnit_iff_ne_zero.mpr hh, one_mul]
    exact gaussSum_one_left hψ

section
variable (χ : MulChar F ℂ) (ψ : AddChar F ℂ)

theorem gauss_inverse_pair (hχ : χ ≠ 1) (hψ : ψ.IsPrimitive) :
    gaussSum χ ψ * gaussSum χ⁻¹ ψ = χ (-1) * (Fintype.card F : ℂ) := by
  rw [← mul_gaussSum_inv_eq_gaussSum χ⁻¹, mul_left_comm,
    gaussSum_mul_gaussSum_eq_card hχ hψ, MulChar.inv_apply', inv_neg_one]

def normalizedGauss : ℂ :=
  gaussSum χ ψ / (Real.sqrt <| Fintype.card F : ℂ)

theorem normalizedGauss_inverse_pair (hχ : χ ≠ 1) (hψ : ψ.IsPrimitive) :
    normalizedGauss χ ψ * normalizedGauss χ⁻¹ ψ = χ (-1) := by
  have hs : (Real.sqrt <| Fintype.card F : ℂ) ^ 2 = (Fintype.card F : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg <| Fintype.card F : (0 : ℝ) ≤ _)
  unfold normalizedGauss
  rw [div_mul_div_comm, ← pow_two, hs, gauss_inverse_pair χ ψ hχ hψ]
  exact mul_div_cancel_right₀ _ <| by exact_mod_cast Fintype.card_ne_zero

end

theorem finite_gauss_convolution (χ ξ : MulChar F ℂ) (ψ : AddChar F ℂ) (h : F) :
    (∑ d : F, χ d * frequencyGauss ξ ψ (h - d)) =
      χ⁻¹ (-1) * gaussSum χ ψ * frequencyGauss (ξ * χ⁻¹) ψ h := by
  classical
  have hfreq (v : F) :
      ξ v * (∑ d : F, χ d * ψ (-(v * d))) =
        χ⁻¹ (-1) * gaussSum χ ψ * (ξ v * χ⁻¹ v) := by
    by_cases hv : v = 0
    · subst v
      simp [MulChar.map_zero]
    · have he := gaussSum_mulShift_eq χ ψ <| Units.mk0 (-v) <| neg_ne_zero.mpr hv
      simp only [gaussSum, AddChar.mulShift_apply, Units.val_mk0] at he
      rw [show χ⁻¹ (-v) = χ⁻¹ (-1) * χ⁻¹ v by rw [← map_mul]; congr 1; ring] at he
      rw [show (∑ d : F, χ d * ψ (-(v * d))) =
          χ⁻¹ (-1) * χ⁻¹ v * gaussSum χ ψ by
        simpa only [neg_mul, gaussSum] using he]
      ring
  unfold frequencyGauss
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ =
        ∑ v : F, ψ (h * v) * (ξ v * ∑ d : F, χ d * ψ (-(v * d))) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [show (h - d) * v = h * v + -(v * d) by ring, ψ.map_add_eq_mul]
      ring
    _ = ∑ v : F, ψ (h * v) *
        (χ⁻¹ (-1) * gaussSum χ ψ * (ξ v * χ⁻¹ v)) := by simp_rw [hfreq]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      rw [MulChar.mul_apply]
      ring

end OAI.SevenEighths.ProbeGauss
